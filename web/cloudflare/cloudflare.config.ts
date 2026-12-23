import { bindings, defineConfig, exports } from "cf/config"
import * as entrypoint from "./src/index.ts" with { type:"cf-worker" }

const name="naruto-card-2-lean4"
export default defineConfig({
  worker:{
    name,
    entrypoint,
    compatibilityDate:"2026-10-01",
    domains:["kagefusha.discord.jp"],
    workersDev:true,
    assets:{
      notFoundHandling:"none",
      runWorkerFirst:["/","/index.html","/auth/*","/signal","/signal/*"],
    },
    exports:{ SignalingRoom:exports.durableObject({storage:"sqlite"}) },
    env:{
      ASSETS:bindings.assets(),
      DB:bindings.d1({name:"kagefusha-accounts",id:"f6eaeeba-88ba-41dd-a4e8-8f2439df5a23"}),
      AUTH_LIMIT:bindings.rateLimit({namespace:"27462",simple:{limit:30,period:60}}),
      ROOMS:bindings.durableObject({worker:name,exportName:"SignalingRoom"}),
      RECORD_LIMIT:bindings.rateLimit({namespace:"27463",simple:{limit:180,period:60}}),
      ROOM_LIMIT:bindings.rateLimit({namespace:"27461",simple:{limit:30,period:60}}),
      TURN_KEY_ID:bindings.secret(),
      TURN_API_TOKEN:bindings.secret(),
    },
  },
})
