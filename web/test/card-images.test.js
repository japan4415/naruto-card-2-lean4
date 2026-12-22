import test from "node:test"
import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {imageURL,imageSources} from "../public/card-images.js"

const versioned=new Set(["N-001","N-008","N-012"])

test("every printed practice number has its checked torecoladesk image", async()=>{
  const deck=await readFile(new URL("../../NarutoCard/Cards/Practice.lean",import.meta.url),"utf8")
  const numbers=new Set(deck.match(/(?:N|SP)-\d{3}/g))
  assert.equal(numbers.size,22)
  const urls=new Set()
  for(const number of numbers) {
    const url="https://torecadesk.com/wp-content/uploads/2026/12/naruto-jp-"+
      number.toLowerCase()+(versioned.has(number)?"-v02":"")+"-215x300.webp"
    assert.equal(imageURL(number),url,number)
    urls.add(url)
  }
  assert.equal(urls.size,numbers.size)
  for(const unknown of ["N-011","constructor","__proto__","https://example.com/test",null,["N-012"]])
    assert.equal(imageURL(unknown),undefined)
})

test("only catalogued HTTPS origins can extend img-src",()=>{
  assert.equal(imageSources(),"'self' data: https://torecadesk.com")
  assert.equal(imageSources(["https://art.example/a","https://art.example/b?v=1"]),
    "'self' data: https://art.example")
  for(const bad of ["http://example.com/p","//example.com","https://*.example/x",
    "data:image/svg+xml,x","https://user@example.com/a","javascript:void(0)"])
    assert.throws(()=>imageSources([bad]))
})
