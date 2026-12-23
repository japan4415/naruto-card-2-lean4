# Cloudflareで対戦卓を公開する

[オンライン対戦卓](https://kagefusha.discord.jp/)のWorker名は `naruto-card-2-lean4`。実装は[Worker](src/index.ts)、[Cloudflareの設定](cloudflare.config.ts)、[ブラウザ側の通信](../public/rtc.js)に分かれる。通常の対戦にローカルサーバーは不要。

## パスキーとD1

公開版のWebAuthnのRP IDは `kagefusha.discord.jp`。旧 `workers.dev` の入口からは新しいURLに転送し、認証と対戦APIは旧ホストでは受け付けない。練習を開くだけでは認証APIを呼ばない。

- [Workerの認証処理](src/auth.ts)は[SimpleWebAuthn](https://simplewebauthn.dev/docs/packages/server)でチャレンジ、オリジン、RP ID、本人確認を検証する。パスキーは端末から検索可能な形式で保存する。登録だけではセッションを作らず、署名を検証してログインする。
- [D1](migrations/0001_passkeys.sql)にはプレイヤー名、ランダムなユーザーID、資格情報ID、公開鍵、カウンター、認証用の一時データを保存する。秘密鍵は受け取らない。5分で失効するチャレンジはブラウザのCookieに紐付け、検証時に1回だけ消費する。セッションは30日で失効する。予備キーの追加には発行後5分以内のセッションが必要。
- Cookieは `__Host-` 接頭辞、Secure、HttpOnly、SameSite=Lax、Path=/ を使う。セッショントークンとチャレンジ用Cookieの値はハッシュ化して照合する。ログアウトでセッションを削除し、期限切れデータは次の認証開始時に掃除する。
- 部屋の作成、参加、復帰、WebSocketへの切り替えでログインを確認する。席ごとにプレイヤーIDを保持し、接続情報の再交換時にも両席のセッションを検査する。対戦の手はWebRTCで直接交換し、ログインしてもホストが盤面を管理する仕組みは同じ。

## 公開ロビーの検索と待機

[D1のロビー一覧](migrations/0002_lobbies.sql)には公開募集と友人限定の募集を登録する。友人限定では一覧の取得時と参加時にD1で友人関係を確認する。招待リンクを使った場合も同じ制限を適用する。1アカウントにつき同時に1件。ホストのWebSocketが接続されると一覧に載り、ログイン中の他の利用者から公開範囲に応じて検索できる。検索結果は古い募集から最大60件で、ロビーID、プレイヤー名、公開範囲、開始局面、自席と先攻の設定に限る。招待の秘密値、復帰キー、アカウントID、セッション情報は返さない。

待機中は30秒ごとの接続確認で掲載期限を95秒先まで延ばす。ホストの切断で非表示にし、切断通知が来なければ掲載期限で除外する。募集の取り消しにはホストのアカウントと席のキーが必要。参加・取り消し・部屋の失効時に行を削除する。ログアウトによるセッション削除も反映する。

一覧は参加先の検索に使い、席の確定は部屋ごとのDurable Objectで行う。公開参加と招待リンクによる参加は同じ空席を使う。参加済みの部屋では、最初の参加者だけが従来の復帰手順を使える。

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
- D1の初回構築や変更時は `cloudflare.config.ts` のDBのIDを指定して `npx cf d1 migrations apply <DBのID>` をデプロイ前に実行する。別の環境ではDBとドメインを分ける。
- ローカルWorkerは `npx cf d1 migrations apply <DBのID> --local` の後に `npm run dev` で起動する。[開発用の対戦卓](http://localhost:8788/)は本番とは別の認証先になる。別のターミナルで `npm run test:passkey` と `npm run test:online` を実行すると、インストール済みのChromeと仮想認証器で登録、再利用拒否、予備キー、招待、復帰、対戦、ログアウトを検査する。`npm run test:online -- --lifecycle` は切断後の再募集と一覧・招待の同時参加を検査する。さらに `--idle` を付けると、待機画面を閉じたまま100秒後にも募集が残ることを確認する。短時間に繰り返すとローカルでも回数制限がかかる。TURN設定がない場合はSTUNで直接接続を試す。Node版の接続検査は[ブラウザ版の検証手順](../README.md)を参照。
- 更新時は `npx cf auth whoami` で公開先のアカウントを確認し、ビルド済みのファイルを `npm run deploy` で反映する。デプロイ後に表示されたURLとバージョンを確認する。ルームの状態を持つため、通信形式を変更するときは既存の対戦への影響も確認する。

## WebRTCとTURN

1. `POST /signal` は部屋の作成、公開募集の照会、参加、取り消し、復帰を扱う。招待リンクは1回だけ使用でき、参加時にゲスト専用の復帰キーへ交換する。ゲストは同じタブを再読み込みして復帰できる。
2. `/signal/<room>` のWebSocketは同じオリジンと席のキーを検査する。ホストとゲストが揃うと、接続に必要な情報を交換する。部屋の期限は作成から4時間。手札、山札順、対戦記録はDurable Objectに保存しない。
3. 対戦の操作と席別の表示はWebRTCのデータチャネルで交換する。ホストのブラウザが判定を行う。ホストが再読み込みすると対戦は失われる。

専用のCloudflare Realtime TURNキーのIDと秘密値を、それぞれWorkerの `TURN_KEY_ID` と `TURN_API_TOKEN` に登録する。既存の公開先には登録済み。初回やローテーション時は、リポジトリ外の所有者だけが読めるJSONにこの2項目を用意し、`npx cf deploy --prebuilt --secrets-file <ファイルパス>` を使う。秘密値は配布物やログに含めず、登録確認後は一時ファイルを削除する。

ブラウザには[短期の認証情報](https://developers.cloudflare.com/realtime/turn/generate-credentials/)を渡す。有効期限は1時間。発行に失敗した場合はSTUNで直接接続を試す。中継を使う場合は[TURNの利用量と料金](https://developers.cloudflare.com/realtime/turn/faq/)に注意する。

## 公開後の検査

- 未ログインで初手から練習でき、通信対戦はログインを求めることを確認する。対戦の検査では両者がそれぞれパスキーでログインする。

- 初手から部屋を作成し、片方は「このまま」、もう片方は「全部引き直す」を選ぶ。最初のドローは1枚。手番を渡すと次の席が2枚引く。
- ゲストが初手確認中に再読み込みし、ホストが確定した初手を維持したまま再開できることを確認する。
- ブラウザのWebRTC統計で選択されたICE候補の種別を確認する。直接接続と、テスト時だけ両席の `iceTransportPolicy` を `relay` に限定した中継接続で同じ局面を試す。認証情報やSDPは記録しない。
