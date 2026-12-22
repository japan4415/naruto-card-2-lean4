# カードごとの検証範囲

2026年12月22日現在、[登録表](../NarutoCard/Cards/Registry.lean)には体験会の21番号、スタートデッキのリーダー3番号、登場カード1番号がある。根拠は[調査記録の§4〜7](rules-research.md)にまとめた。N系とSP-001には `demo-2026-12`、ST系には `starter-preview` の版を使う。

[対戦記録の定理](../NarutoCard/Tests/RegisteredPaths.lean) `Fixture.Paths.registered_coverage` は、登録した各番号について、初期配置からそのカードを使い、効果を解決して同じターンのメインフェイズに戻れる記録が少なくとも1つあることを示す。番号の一覧は登録表と重複回数まで一致する。

[記録の検査](../NarutoCard/Tests/ExampleRun.lean)では、対象の1手で実際に使う個体の番号、版、カード定義を照合する。自動処理、応答、選択を含む記録のどの位置でも、[直前までの再生で到達する状態に対して `Covered` と `Step` が成り立ち、遷移先も整合する](../NarutoCard/Game/Replay.lean)。

任意の手順で到達した局面については、[全入力の判定条件](../NarutoCard/Game/InputCoverage.lean)を証明した。`Input.Known` が成立すれば成功か違反に決まり、成立しなければ未裁定か未対応になる。[次の手がある条件](../NarutoCard/Game/AnyStep.lean)には、パスが保留されても追加のサポートを発動できる場合を含む。

| 検証する手順 | 番号数 | 記録の前提 |
| --- | ---: | --- |
| [通常登場、登場時効果、リーダーの起動](../NarutoCard/Tests/InitialPaths.lean) | 9 | 体験会の進行。スタートデッキのリーダー3枚はテスト用の色と山札を使う |
| [メインでのサポート](../NarutoCard/Tests/MainSupportPaths.lean) | 4 | 全体KOの使用後はトラッシュに置く |
| [EX登場と検索・公開・攻撃制限](../NarutoCard/Tests/EXPaths.lean) | 4 | N-003は番号で同一性を判定。山札の検索後は残った順序を保つ |
| [相手の攻撃への応答](../NarutoCard/Tests/DefensePaths.lean) | 6 | 防御側から応答し、解決後にサポート領域に残るカードはトラッシュに置く |
| [相手のサポートの無効化](../NarutoCard/Tests/CounterPaths.lean) | 2 | 上の応答条件に加え、後から発動した効果を先に解決し、無効化された支払いを戻さない |

体験会の山札は[検証用の配分](../NarutoCard/Tests/Integrated.lean)を使った。N-007とSP-001は1回の通常登場で両方を使うので、同じ入力列をそれぞれの番号で照合している。手作業で組んだ[局面単位の検査](../NarutoCard/Tests/Witness.lean)も別に残した。局面を固定した境界例と、初期配置から進める例を使い分ける。

[拒否例の定理](../NarutoCard/Tests/Boundaries.lean) `Fixture.Paths.registered_boundary` は、各番号の成功例と同じ局面で、支払う枚数や選ぶ個体を変えた手を検査する。想定した理由で拒否されることと、その入力ではどの状態にも遷移できないことを示した。[`registered_replay`](../NarutoCard/Tests/RegisteredReplay.lean) は、後続の入力を変えても最初の拒否理由が変わらないことを保証する。詳しい条件と再検査の方法は[設計と実装の照合結果](design-review.md)を参照。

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
| N-011 | **未登録**。[調査記録](rules-research.md)に版の違いと再構成資料の照合結果を記載 | 印刷値と能力の有無を判読できる原資料 |
| N-012、ST02-001 | [最後の1枚を引いた後の山札戻しと除外](../NarutoCard/Tests/Replay.lean) | 空の山札を効果の途中で判定するか。比較には体験会の進行を使用 |
| N-013 | [選択後の公開と特徴に応じた攻撃制限](../NarutoCard/Tests/Reveal.lean)、[最後の1枚として登場する例](../NarutoCard/Tests/EmptyReveal.lean) | 山札が空で公開できない場合 |
| N-014 | [2枚を使った登場と次の相手ターンの攻撃制限](../NarutoCard/Tests/EX.lean) | 12月版の本文と製品版の差。夏の資料とは効果が異なる |
| N-019 | [通常登場](../NarutoCard/Tests/Witness.lean)と[戦闘値](../NarutoCard/Tests/Registry.lean) | 個別能力の有無を含む本文全体 |
| N-021 | [先頭を見て上か下に置き、保留した攻撃を再開](../NarutoCard/Tests/Inspect.lean) | 山札が空のときの確認処理 |
| N-022 | [先頭を公開し、EX以外なら登場させる](../NarutoCard/Tests/SingleEX.lean)、[後のドローで1枚不足する例](../NarutoCard/Tests/ShortDraw.lean) | 最後の1枚を登場させたときの勝敗と登場時効果の順序 |
| ST03-001、SP-001 | [登場カードを再びアクティブにして同じターンに登場](../NarutoCard/Tests/Leader.lean) | 製品版の場の上限や追加の登場制限 |

## 裁定が出たときの照合手順

1. [調査記録](rules-research.md)に発表日、対象版、本文の参照先を追記する。公式の全番号を `Cards.omissions` に渡し、未登録の番号を特定する。同じ番号でも版と本文は別に照合する。
2. [裁定の設定](../NarutoCard/Model/Catalog.lean)と関連する規則を更新する。例えば山札切れは [`cycle_last` と `select_empty`](../NarutoCard/Effects/Leader.lean)、初回の疾走は [`first_haste`](../NarutoCard/Rules/Attack.lean) から確認できる。使用済みサポートの移動先には現在、トラッシュと除外を指定できる。[解決処理](../NarutoCard/Effects/Resolve.lean)で扱えない移動先が公式に示された場合は規則を追加する。
3. 本文の各能力について、必要な入力と処理、発動できない条件、解決後の状態を対応付ける。代表局面を追加し、`lake build` で定理と具体例を再検査する。
4. [設計§7](design.md)に従って、対象版で到達しうる状態と該当する全入力について `Covered` を示す。[`Reachable.covered_iff_known`](../NarutoCard/Game/InputCoverage.lean) を使えば、対象版で各入力に必要な情報がそろうかを調べられる。進行用に選んだ入力だけを対象にする [`CoversStrategy`](../NarutoCard/Game/Progress.lean) よりも広い範囲が必要になる。
