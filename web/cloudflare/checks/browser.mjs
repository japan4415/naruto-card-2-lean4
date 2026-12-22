import {chromium} from "playwright-core"

export const origin="http://localhost:8788"
export const launch=()=>chromium.launch({channel:"chrome"})
export async function device(page) {
  const session=await page.context().newCDPSession(page)
  await session.send("WebAuthn.enable")
  const add=()=>session.send("WebAuthn.addVirtualAuthenticator",{options:{
    protocol:"ctap2",transport:"internal",hasResidentKey:true,hasUserVerification:true,
    isUserVerified:true,automaticPresenceSimulation:true
  }})
  const first=await add()
  return async()=>{
    await session.send("WebAuthn.removeVirtualAuthenticator",first)
    await add()
  }
}
