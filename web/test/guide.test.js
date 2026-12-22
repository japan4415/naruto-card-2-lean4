import test from "node:test"
import assert from "node:assert/strict"
import { actionHints, fillPayment, placement, targets } from "../public/guide.js"

const card={key:"H0",kind:"normal",support:{}}
const ex={key:"H1",kind:"ex",minimum:10}
const v={player:1,phase:"main",self:{seat:1,leader:{key:"L"},hand:[card,ex],support:[null],summonRest:true,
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

test("the acting seat sees offers for accessible cards and attacks only",()=>{
  assert.deepEqual([...actionHints(v)],[["H0","セット"],["F0","攻撃"]])
  const self={...v.self,hand:[card,{...ex,single:true}],summonRest:false}
  assert.deepEqual([...actionHints({...v,self})],[["H0","登場・セット"],["H1","EX登場"],["F0","攻撃"]])
  assert.equal(actionHints({...v,player:0}).size,0)
  assert.equal(actionHints({...v,choice:{kind:"top"}}).size,0)
  assert.equal(actionHints({...v,phase:"draw"}).size,0)
})

test("response offers honor support issues, capacity and already revealed cards",()=>{
  const slots=[{up:false,face:{key:"S0"}},{up:true,face:{key:"S1"}}]
  const hints={support:{S0:{issue:""},S1:{issue:""},H0:{issue:""}}}
  const view={...v,phase:"window",hints,self:{...v.self,support:slots}}
  assert.deepEqual([...actionHints(view)],[["S0","発動"]])
  assert.deepEqual([...actionHints({...view,self:{...v.self,support:[null]}})],[["H0","発動"]])
  assert.equal(actionHints({...view,hints:{support:{S0:{issue:"no targets"}}}}).size,0)
})

test("payment suggestions preserve picks and skip spent chakra without paying",()=>{
  const chakra=[false,true,true,false,true], picks=[2]
  assert.deepEqual(fillPayment(chakra,picks,2),[2,1])
  assert.deepEqual(fillPayment(chakra,[],4),[1,2,4])
  assert.deepEqual(fillPayment(chakra,[],0),[])
  assert.deepEqual(picks,[2])
  assert.deepEqual(chakra,[false,true,true,false,true])
})
