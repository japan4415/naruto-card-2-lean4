# カードごとの検証範囲

2026年12月22日現在、[登録表](../NarutoCard/Cards/Registry.lean)には体験会の21番号、スタートデッキのリーダー3番号、登場カード1番号がある。根拠は[調査記録の§4〜7](rules-research.md)にまとめた。N系とSP-001には `demo-2026-12`、ST系には `starter-preview` の版を使う。

[代表局面の定理](../NarutoCard/Tests/Witness.lean) `Fixture.registered_step` は、登録した各番号について、次の条件を満たす入力が少なくとも1つ存在することを示す。

- 入力で使う個体の番号と版が一致し、色をテスト用に置き換えたカード定義が登録内容と一致する。
- 遷移前の盤面が整合し、その入力に必要な処理と裁定がそろっている。
- 合法な遷移先が存在し、遷移後の盤面も整合する。

ここで扱うのは手作業で組んだ局面からの1手。発動後に選択や応答が残る場合もある。局面ごとの解決結果は下表の検査で確認できる。初期配置からの入力列は[体験会の統合例](../NarutoCard/Tests/Integrated.lean)と[対戦記録](../NarutoCard/Tests/Replay.lean)にある。代表局面のすべてに初期配置から到達できるか、各カードの全能力を網羅したかは未確認。

## 能力と境界例

同じ処理を使う番号は1行にまとめた。解決例では片方の番号を代表に使う場合がある。未確認の点には、モデルで仮定を置いたものと、判断を保留したものの両方を含む。

| 番号 | 検査している処理 | 公式資料で確認する点 |
| --- | --- | --- |
| N-001、ST01-001 | [パワーを3増やす。ST版は同一ターンの再使用を拒否](../NarutoCard/Tests/Power.lean) | N-001の再使用、相手のキャラクターを強化できるか |
| N-002 | [自身を登場させ、選んだ対象のパワーを倍にする](../NarutoCard/Tests/Double.lean) | 加算との順序、倍化の重複、対象を決める時点 |
| N-003 | [異なる2枚の条件、検索の見送り、無効状態での登場](../NarutoCard/Tests/EX.lean) | 同一性を番号と名前のどちらで判定するか、検索後のシャッフル、無効状態の疾走 |
| N-004、N-015 | [両者の場を空にし、トラッシュに移す](../NarutoCard/Effects/KO.lean) | 同時KOを受けたカードの並び順と誘発順 |
| N-005 | [パワー条件と自来也の検索](../NarutoCard/Tests/SingleEX.lean) | 山札を検索した後のシャッフル |
| N-006、N-017 | [レスト中の対象のKO、重複指定の拒否](../NarutoCard/Tests/Resolve.lean) | 解決前に対象の状態が変わったときの処理 |
| N-007 | [強化による疾走と先攻・後攻それぞれの初回攻撃](../NarutoCard/Tests/Integrated.lean) | 初回攻撃禁止との優先順位、宣言後に疾走を失った場合 |
| N-008、N-018 | [登場後の攻撃中止とライフ回復の違い](../NarutoCard/Tests/Resolve.lean) | 応答の優先順位と複数の効果の解決順 |
| N-009、N-016 | [相手の発動の無効化、ライフ減少、支払いと移動先](../NarutoCard/Tests/Resolve.lean) | 無効化できる発動の範囲、支払いを戻すか、カードをどこに置くか |
| N-010、N-020 | [EXを除くKOと、EXも対象にできる手札戻し](../NarutoCard/Tests/Targets.lean) | 対象が場を離れた場合の攻撃続行や再選択 |
| N-011 | **未登録**。[会場写真の掲載元](https://www.torecajapan.jp/articles/100132)に画像補完の記載がある | 印刷値と能力の有無を判読できる原資料 |
| N-012、ST02-001 | [最後の1枚を引いた後の山札戻しと除外](../NarutoCard/Tests/Replay.lean) | 空の山札を効果の途中で判定するか。比較には体験会の進行を使用 |
| N-013 | [選択後の公開と特徴に応じた攻撃制限](../NarutoCard/Tests/Reveal.lean) | 山札が空で公開できない場合 |
| N-014 | [2枚を使った登場と次の相手ターンの攻撃制限](../NarutoCard/Tests/EX.lean) | 12月版の本文と製品版の差。夏の資料とは効果が異なる |
| N-019 | [通常登場](../NarutoCard/Tests/Witness.lean)と[戦闘値](../NarutoCard/Tests/Registry.lean) | 個別能力の有無を含む本文全体 |
| N-021 | [先頭を見て上か下に置き、保留した攻撃を再開](../NarutoCard/Tests/Inspect.lean) | 山札が空のときの確認処理 |
| N-022 | [先頭を公開し、EX以外なら登場させる](../NarutoCard/Tests/SingleEX.lean) | 最後の1枚を登場させたときの勝敗と登場時効果の順序 |
| ST03-001、SP-001 | [登場カードを再びアクティブにして同じターンに登場](../NarutoCard/Tests/Leader.lean) | 製品版の場の上限や追加の登場制限 |

## 裁定が出たときの照合手順

1. [調査記録](rules-research.md)に発表日、対象版、本文の参照先を追記する。公式の全番号を `Cards.omissions` に渡し、未登録の番号を特定する。同じ番号でも版と本文は別に照合する。
2. [裁定の設定](../NarutoCard/Model/Catalog.lean)と関連する規則を更新する。例えば山札切れは [`cycle_last` と `select_empty`](../NarutoCard/Effects/Leader.lean)、初回の疾走は [`first_haste`](../NarutoCard/Rules/Attack.lean) から確認できる。使用済みサポートの移動先には現在、トラッシュと除外を指定できる。[解決処理](../NarutoCard/Effects/Resolve.lean)で扱えない移動先が公式に示された場合は規則を追加する。
3. 本文の各能力について、必要な入力と処理、発動できない条件、解決後の状態を対応付ける。代表局面を追加し、`lake build` で定理と具体例を再検査する。
4. [設計§7](design.md)に従って、対象版で到達しうる状態と該当する全入力について `Covered` を示す。進行用に選んだ入力だけを対象にする [`CoversStrategy`](../NarutoCard/Game/Progress.lean) よりも広い範囲が必要になる。
