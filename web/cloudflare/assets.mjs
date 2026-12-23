import {imageSources} from "../public/card-images.js"
import {createHash} from "node:crypto"
import {mkdir, readFile, rm, writeFile} from "node:fs/promises"
import {dirname, join} from "node:path"
import {fileURLToPath} from "node:url"

const here=dirname(fileURLToPath(import.meta.url))
const source=join(here,"../public")
const output=join(here,"public")
const files=new Map()
async function add(name) {
  const data=await readFile(join(source,name))
  files.set(name,data)
  return data
}

// Only the current Lean runtime and program, never old builds, audit traces or test pages.
for(const file of ["index.html","table.css","app.js","account.js","matching.js","friends.js","snapshot.js","viewer.js","spectate.js","records.js","host.js","guide.js","draw.js",
  "card-images.js","feedback.js","rtc.js","worker.js"]) await add(file)
const config=JSON.parse(await add("engine/app.json"))
for (const key of ["runtime","program"]) {
  const bundle=config[key]
  if (!/^vir\/[a-f0-9]{64}\/bundle\.json$/.test(bundle)) throw Error(key)
  const base=dirname(bundle)
  const manifest=JSON.parse(await add("engine/"+bundle))
  if (base!=="vir/"+manifest.contentId) throw Error("Unexpected content ID")
  for (const {path,byteLength,sha256} of manifest.descriptor.files) {
    if (!/^(?:parts\/\d+\.irpkg|program\.irpkg(?:-set\.json)?|runtime\.(js|wasm)|NOTICE|LICENSE|lean-LICENSES?)$/.test(path))
      throw Error("Unexpected runtime file: "+path)
    const data=await add("engine/"+base+"/"+path)
    if (data.length!==byteLength || createHash("sha256").update(data).digest("hex")!==sha256)
      throw Error("Corrupt Lean asset: "+path)
  }
}
if (!files.has("engine/"+config.loader) || !files.has("engine/"+dirname(config.runtime)+"/runtime.wasm"))
  throw Error("Incomplete runtime")
files.set("_headers",Buffer.from(`/*
  Referrer-Policy: no-referrer
  X-Content-Type-Options: nosniff
  X-Frame-Options: DENY
  Cache-Control: no-cache
  Permissions-Policy: camera=(), microphone=(), geolocation=()
  Content-Security-Policy: default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self' 'unsafe-inline'; img-src ${imageSources()}; connect-src 'self'; worker-src 'self'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'
`))
await rm(output,{recursive:true,force:true})
for(const [name,data] of files) {
  await mkdir(dirname(join(output,name)),{recursive:true})
  await writeFile(join(output,name),data)
}
// Use the same validated runtime and package order for the Worker build.
// Workers instantiate a statically imported Wasm module. No dynamic compilation.
const generated=join(here,"generated")
const root="engine/"+dirname(config.program)+"/"
const bundle=JSON.parse(files.get("engine/"+config.program))
const runtime=JSON.parse(files.get("engine/"+config.runtime))
const {compatibility}=bundle.descriptor
if(JSON.stringify(compatibility)!==JSON.stringify(runtime.descriptor.compatibility))
  throw Error("Incompatible program and runtime")
const set=JSON.parse(files.get(root+"program.irpkg-set.json"))
const packages=set.packages.map(({path,byteLength,sha256})=>{
  const bytes=files.get(root+path)
  if(!bytes || bytes.length!==byteLength || createHash("sha256").update(bytes).digest("hex")!==sha256)
    throw Error("Invalid package member "+path)
  return bytes.toString("base64")
})
await mkdir(generated,{recursive:true})
// Rebuilding unchanged inputs must not restart a running development room.
async function generate(name,bytes) {
  const path=join(generated,name)
  const previous=await readFile(path).catch(()=>null)
  if(!previous?.equals(bytes)) await writeFile(path,bytes)
}
await generate("runtime.wasm",files.get("engine/"+dirname(config.runtime)+"/runtime.wasm"))
await generate("program.json",Buffer.from(JSON.stringify({compatibility,packages,id:bundle.contentId})))
console.log("Prepared",files.size,"files for Workers Static Assets")
