import {openOwnedProgram} from "../../.lake/packages/lean_vir/web/src/resources/owned-program.js"
import {createVirRuntimeFactory} from "../../.lake/packages/lean_vir/web/src/runtime/factory.js"
import {assertResourceCompatibility} from "../../.lake/packages/lean_vir/web/src/resources/compatibility.js"

export async function runtime(wasmModule,{compatibility,packages}) {
  assertResourceCompatibility(compatibility)
  const factory=createVirRuntimeFactory({wasmModule})
  const program=await openOwnedProgram({
    expected:new Map(),
    prepare:()=>({
      compatibility,
      packages:packages.map(data=>Uint8Array.from(atob(data),ch=>ch.charCodeAt(0))),
      instantiate:()=>factory.instantiate()
    })
  })
  return {
    call:command=>JSON.parse(program.call("Table.submit",command)),
    close:()=>program.dispose()
  }
}
