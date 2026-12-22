# ブラウザ版のビルド

リポジトリ直下のLean環境と同じ4.36.0を使う。Web用の依存はこのディレクトリだけにある。

```sh
cd web
lake exe publish
lake env lean --run Check.lean
uv run --no-project python -m http.server 41836 --bind 127.0.0.1 --directory public
```

[照合ページ](http://127.0.0.1:41836/test.html)をChromeで開く。初回ビルドは依存と対応するランタイムをダウンロードする。Leanのソースを変更したら上のビルドと照合データ生成をやり直す。配布するファイルは `public/` 以下だけ。生成物とライセンス表示を含む `engine/` はGitの管理外。

[Lean VIR v4.36.0](https://github.com/leanprover/lean-vir/tree/v4.36.0) のWASM版インタープリターで、`Table.Program` が使うLeanの中間表現を実行する。判定はWorker内に閉じ、対戦ごとに新しいWorkerを作る。照合ページは同じ入力に対するローカルLeanとWorkerの出力を比較する。
