# Cloudflareで対戦卓を公開する

[オンライン対戦卓](https://naruto-card-2-lean4.raiden000discord.workers.dev/)のWorker名は `naruto-card-2-lean4`。実装は[Worker](src/index.ts)、[Cloudflareの設定](cloudflare.config.ts)、[ブラウザ側の通信](../public/rtc.js)に分かれる。通常の対戦にローカルサーバーは不要。

## ビルドと更新

Lean 4.36.0、Elan、Lake、Node.js 24.24.0で確認した。リポジトリのルートから次の順で実行する。公開先の変更は手動で行う。

```sh
cd web
lake exe publish
cd cloudflare
npm ci
npm test
npm run typecheck
npm run build
npx cf deploy --prebuilt --dry-run
```

- `npm run build` が[配布物の生成](assets.mjs)を実行する。対戦UI、現在のマニフェストが指定するLeanのランタイムとプログラム、ライセンスを `public/` に集める。旧版、検査用の記録とページは含めない。
- ローカルWorkerで確認する場合は `npm run dev` を使う。TURN設定がない場合はSTUNで直接接続を試す。Node版の接続検査は[ブラウザ版の検証手順](../README.md)を参照。
- 更新時は `npx cf auth whoami` で公開先のアカウントを確認し、ビルド済みのファイルを `npm run deploy` で反映する。デプロイ後に表示されたURLとバージョンを確認する。ルームの状態を持つため、通信形式を変更するときは既存の対戦への影響も確認する。

## WebRTCとTURN

1. `POST /signal` が部屋を作成する。招待リンクは1回だけ使用でき、参加時にゲスト専用の復帰キーへ交換する。ゲストは同じタブを再読み込みして復帰できる。
2. `/signal/<room>` のWebSocketは同じオリジンと席のキーを検査する。ホストとゲストが揃うと、接続に必要な情報を交換する。部屋の期限は作成から4時間。手札、山札順、対戦記録はDurable Objectに保存しない。
3. 対戦の操作と席別の表示はWebRTCのデータチャネルで交換する。ホストのブラウザが判定を行う。ホストが再読み込みすると対戦は失われる。

専用のCloudflare Realtime TURNキーのIDと秘密値を、それぞれWorkerの `TURN_KEY_ID` と `TURN_API_TOKEN` に登録する。既存の公開先には登録済み。初回やローテーション時は、リポジトリ外の所有者だけが読めるJSONにこの2項目を用意し、`npx cf deploy --prebuilt --secrets-file <ファイルパス>` を使う。秘密値は配布物やログに含めず、登録確認後は一時ファイルを削除する。

ブラウザには[短期の認証情報](https://developers.cloudflare.com/realtime/turn/generate-credentials/)を渡す。有効期限は1時間。発行に失敗した場合はSTUNで直接接続を試す。中継を使う場合は[TURNの利用量と料金](https://developers.cloudflare.com/realtime/turn/faq/)に注意する。

## 公開後の検査

- 初手から部屋を作成し、片方は「このまま」、もう片方は「全部引き直す」を選ぶ。最初のドローは1枚。手番を渡すと次の席が2枚引く。
- カットインの練習で、ゲストが3枚目のチャクラでN-018を発動する。ゲストの再読み込み後に支払いが1枚のままか確認する。両者がパスすると19手目の回復と20手目の被弾が両席に残る。
- ブラウザのWebRTC統計で選択されたICE候補の種別を確認する。直接接続と、テスト時だけ両席の `iceTransportPolicy` を `relay` に限定した中継接続で同じ局面を試す。認証情報やSDPは記録しない。
