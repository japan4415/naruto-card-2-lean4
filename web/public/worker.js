// Only this worker owns the program and the mutable Lean session.
const url = new URL("./engine/app.json", import.meta.url)
async function load() {
  const response = await fetch(url, { cache: "no-store" })
  if (!response.ok) throw new Error("web で lake exe publish を実行してください")
  const { loader, runtime, program } = await response.json()
  const { createProgram } = await import(new URL(loader, url))
  return createProgram({
    runtimeManifestUrl: new URL(runtime, url),
    programManifestUrl: new URL(program, url),
  })
}

const ready = load()
self.onmessage = async ({ data }) => {
  try {
    const engine = await ready
    const result = engine.call("Table.submit", data)
    self.postMessage({ result })
    if (data === "close") {
      engine.dispose()
      self.close()
    }
  } catch (error) {
    self.postMessage({ error: String(error) })
    self.close()
  }
}
