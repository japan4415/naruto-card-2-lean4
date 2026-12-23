import test from "node:test"
import assert from "node:assert/strict"
import {publicStep,resultText} from "../public/snapshot.js"

const card={key:"L",number:"N-001",rest:false,pow:4,private:"secret"}
const side=seat=>({seat,life:17,count:2,leader:card,field:[],hand:["secret"],
  support:[null,{up:false,face:{number:"secret"}},null,null,{up:true,face:{...card,key:"S4"}}],
  chakra:[true,true,false,false,false]})
const view={seq:2,turn:1,actor:0,player:0,phase:"choice",self:side(0),other:side(1),
  hints:{private:"secret"},choice:{top:"secret"},events:["secret"]}

test("public snapshots retain counts and visible cards only, including the bottom seat",()=>{
  const step=publicStep({view,action:"choice",by:0,setup:"secret"})
  assert.doesNotMatch(JSON.stringify(step),/secret|"hand"|hints|setup/)
  for(const s of [step.view.self,step.view.other]) {
    assert.equal(s.count,2)
    assert.deepEqual(s.support[1],{up:false})
    assert.equal(s.support[4].face.number,"N-001")
  }
  assert.deepEqual(publicStep(step),step)
  assert.throws(()=>publicStep({view,action:"redraw"}))
  assert.throws(()=>publicStep({view:{...view,self:side(1)},action:"auto"}))
  assert.equal(resultText({action:"timeout",winner:null}),"時間切れ　引き分け")
})
