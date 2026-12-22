import test from "node:test"
import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import {imageURL,imageSources} from "../public/card-images.js"

test("every printed practice number has a URL and local views exist", async()=>{
  const [deck,svg]=await Promise.all([
    readFile(new URL("../../NarutoCard/Cards/Practice.lean",import.meta.url),"utf8"),
    readFile(new URL("../public/landscapes.svg",import.meta.url),"utf8"),
  ])
  const numbers=new Set(deck.match(/(?:N|SP)-\d{3}/g))
  assert.equal(numbers.size,22)
  for(const number of numbers) {
    const url=imageURL(number)
    assert.ok(url,number)
    if (url.startsWith("./")) assert.ok(svg.includes('<view id="'+url.split("#")[1]+'"'),number)
  }
  for(const unknown of ["N-011","constructor","__proto__","https://example.com/test",null,["N-012"]])
    assert.equal(imageURL(unknown),undefined)
})

test("only catalogued HTTPS origins can extend img-src",()=>{
  assert.equal(imageSources(),"'self' data:")
  assert.equal(imageSources(["https://art.example/a","https://art.example/b?v=1"]),
    "'self' data: https://art.example")
  for(const bad of ["http://example.com/p","//example.com","https://*.example/x",
    "data:image/svg+xml,x","https://user@example.com/a","javascript:void(0)"])
    assert.throws(()=>imageSources([bad]))
})
