import { bindings, defineConfig, exports } from "cf/config"
import * as entrypoint from "./src/index.ts" with { type:"cf-worker" }

const name="naruto-card-2-lean4"
export default defineConfig({
  worker:{
    name,
    entrypoint,
    compatibilityDate:"2026-10-01",
    workersDev:true,
    assets:{
      notFoundHandling:"none",
      runWorkerFirst:["/signal","/signal/*"],
    },
    exports:{ SignalingRoom:exports.durableObject({storage:"sqlite"}) },
    env:{
      ASSETS:bindings.assets(),
      ROOMS:bindings.durableObject({worker:name,exportName:"SignalingRoom"}),
      ROOM_LIMIT:bindings.rateLimit({namespace:"27461",simple:{limit:30,period:60}}),
      TURN_KEY_ID:bindings.secret(),
      TURN_API_TOKEN:bindings.secret(),
    },
  },
})
