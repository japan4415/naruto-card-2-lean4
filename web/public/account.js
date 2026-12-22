const $=s=>document.querySelector(s)
const lobby=$("#lobby")
const notice=$("#authStatus")
const signedIn=$("#signedIn"), signedOut=$("#signedOut"), online=$("#online")

async function api(path,body,signal) {
  const res=await fetch("/auth/"+path,{method:"POST",headers:{"Content-Type":"application/json"},
    body:JSON.stringify(body),signal,cache:"no-store"})
  if(res.status===429) throw Error("操作が集中しています。1分ほど待ってから再試行してください。")
  if(res.status===403 && body.action==="add")
    throw Error("パスキーの追加はログイン後5分以内に行えます。ログインし直してください。")
  if(res.status===409) throw Error("このパスキーは登録済みです。")
  if(!res.ok) throw Object.assign(Error(path==="session" || res.status>=500 ?
    "ログイン状態を確認できません。時間をおいてお試しください。" :
    "本人確認ができませんでした。もう一度お試しください。"),{status:res.status})
  return res.json()
}

async function ceremony(action,signal,name) {
  if(!globalThis.PublicKeyCredential?.parseRequestOptionsFromJSON ||
     !PublicKeyCredential.parseCreationOptionsFromJSON || !PublicKeyCredential.prototype.toJSON)
    throw Error("パスキーに対応する最新のブラウザで開いてください。")
  const options=await api("start",{action,name},signal)
  const login=action==="login"
  const publicKey=login ? PublicKeyCredential.parseRequestOptionsFromJSON(options) :
    PublicKeyCredential.parseCreationOptionsFromJSON(options)
  const key=login ? await navigator.credentials.get({publicKey,signal}) :
    await navigator.credentials.create({publicKey,signal})
  if(!key) throw Error("パスキーが見つかりません。")
  await api("finish",{credential:key.toJSON()},signal)
}

function display(user) {
  const test=user?.local && ["localhost","127.0.0.1","[::1]"].includes(location.hostname)
  const authenticated=!!user?.name
  signedIn.hidden=!authenticated
  signedOut.hidden=authenticated || test
  online.hidden=!authenticated && !test
  $("#accountName").textContent=user?.name || ""
  $("#keyCount").textContent=authenticated ? "登録済みのパスキー　"+user.count+"件" : ""
  notice.textContent=test ? "この端末内での通信検査用です。" : ""
}

export function accounts(onLogout,onAccount) {
  const channel=globalThis.BroadcastChannel && new BroadcastChannel("table-account")
  let pending
  function cancel() {
    pending?.abort()
    pending=null
  }
  function loggedOut() {
    cancel()
    display(null)
    onLogout()
    onAccount()
  }
  if(channel) channel.onmessage=loggedOut
  lobby.addEventListener("close",cancel)
  async function run(action) {
    cancel()
    pending=new AbortController()
    const {signal}=pending
    $("#lobbyError").textContent=""
    notice.textContent=action==="session" ? "ログイン状態を確認中…" : "手続き中…"
    signedOut.inert=signedIn.inert=online.inert=true
    try {
      if(action==="logout") {
        await api("logout",{},signal)
        channel?.postMessage("logout")
        loggedOut()
        notice.textContent="ログアウトしました。"
        return
      }
      if(action!=="session") {
        const name=$("#playerName").value.trim()
        if(action==="register" && !name) throw Error("プレイヤー名を入力してください。")
        await ceremony(action,signal,name)
      }
      const user=await api("session",{},signal)
      if(signal.aborted) return
      display(user)
      onAccount()
      if(action==="register") {
        $("#signup").open=false
        $("#register").reset()
        notice.textContent="登録しました。続けてパスキーでログインしてください。"
      }
      if(action==="add") notice.textContent="パスキーを追加しました。"
    } catch(error) {
      if(signal.aborted) return
      notice.textContent=""
      if(error.status===401 || action==="session") {display(null);onAccount()}
      $("#lobbyError").textContent=error.name==="NotAllowedError" ? "本人確認がキャンセルされたか、パスキーを利用できません。" :
        error.name==="InvalidStateError" ? "登録済みのパスキーです。別の保存先をお選びください。" :
        error.name==="Error" ? error.message : "認証を完了できませんでした。接続とブラウザの設定をご確認ください。"
    } finally {
      if(!pending || pending.signal===signal) {
        pending=null
        signedOut.inert=signedIn.inert=online.inert=false
        if(!signal.aborted && !signedOut.hidden && !$("#signup").open) $("#login").focus()
      }
    }
  }
  $("#register").onsubmit=e=>{e.preventDefault();run("register")}
  $("#login").onclick=()=>run("login")
  $("#addPasskey").onclick=()=>run("add")
  $("#logout").onclick=()=>run("logout")
  return ()=>{
    signedIn.hidden=signedOut.hidden=online.hidden=true
    signedIn.open=$("#signup").open=false
    return run("session")
  }
}
