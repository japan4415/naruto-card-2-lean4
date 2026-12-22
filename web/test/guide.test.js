import test from "node:test"
import assert from "node:assert/strict"
import { placement, targets } from "../public/guide.js"

const card={key:"H0",kind:"normal",support:{}}
const ex={key:"H1",kind:"ex",minimum:10}
const v={player:1,phase:"main",self:{seat:1,hand:[card,ex],support:[null],summonRest:true,
  field:[{key:"F0",pow:8},{key:"F1",pow:11}]},
  other:{field:[{key:"xF0",rest:true},{key:"xF1",rest:false}]},
  hints:{support:{H0:{targets:["F1","xF1"]}},attack:{F0:"",F1:"attacker rested"}}}

test("summon slot, set and EX placements are independent",()=>{
  assert.deepEqual(placement(v,card),{field:false,slots:true})
  assert.deepEqual(placement(v,ex),{field:true,slots:false})
  assert.deepEqual(placement({...v,phase:"window"},card),{field:false,slots:false})
  assert.deepEqual(placement({...v,self:{...v.self,summonRest:false,support:[{}]}},card),{field:true,slots:false})
})

test("public targets follow the current seat, request and selected action",()=>{
  assert.deepEqual(targets(v,card,"support"),["F1","xF1"])
  assert.deepEqual(targets(v,v.self.field[0],"attack"),["xL","xF0"])
  assert.deepEqual(targets(v,v.self.field[1],"attack"),[])
  assert.deepEqual(targets(v,ex,"ex"),["F1"])
  assert.deepEqual(targets(v,{mainCost:1},"main"),["F0","F1"])
  assert.deepEqual(targets({...v,choice:{kind:"top"}}),["H0","H1"])
  assert.deepEqual(targets({...v,choice:{kind:"block"}}),["L","xL","F0","F1","xF0","xF1"])
  assert.deepEqual(targets({...v,player:0},card,"support"),[])
})
