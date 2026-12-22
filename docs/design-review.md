# Lean 4の設計と実装の照合結果

[設計](design.md)の8段階を、2026年12月の体験会と公開カードを扱う実装に照らして確認した。**登録25番号のそれぞれについて、同じ到達局面で成功する手と拒否される手を証明した**。成功側は初期配置から効果の解決まで延べ298入力。自動処理と選択も数え、N-007とSP-001の共通の手順は番号ごとに数えた。

対象は[登録表](../NarutoCard/Cards/Registry.lean)にある版と、[検証用の対戦記録](coverage.md)に明記した仮定に限る。公式資料を待つ項目は[調査§6・7](rules-research.md)に残した。局面ごとに判定できる入力を調べると、山札切れで合法な手がなくなる記録が2つ見つかった。

## レビューで見つけた問題と修正

| 問題 | 修正と再検査 |
| --- | --- |
| カード番号が同じでも、指定した版が登録されていないときに構築違反と判定できた | [初期化](../NarutoCard/Rules/Init.lean)の前に番号と版の両方を確認する。リーダー、登場カード、チャクラ、山札の各枠で版を変え、`unsupported` を確かめた。[検査例](../NarutoCard/Tests/Init.lean) |
| 保留中の攻撃や発動に未登録の個体を指定できた。発動の処理列や支払いを差し替えても盤面の整合性検査を通る場合があった | [整合性の条件](../NarutoCard/Model/State.lean)に、登録、カード本文、対象、発動元の位置、支払った個体と表裏、発動間の重複を加えた。場を離れた対象の適格性は解決時に再確認する。[検査例](../NarutoCard/Tests/Progress.lean) |
| KOとEX登場条件による移動は、移動先だけでは区別できなかった | [`stepWithEvents`](../NarutoCard/Game/Step.lean) が成功した1手ごとにKO、EX登場条件、攻撃中止、効果無効化を区別して返す。複数枚の同時KOは1件にまとめ、誘発の順序は決めない。記録を除けば失敗理由も含めて `step` と一致する。[検査例](../NarutoCard/Tests/Step.lean) |
| 全番号に成功例があっても、条件を1つ外したときの拒否までは確認できなかった | [`registered_boundary`](../NarutoCard/Tests/Boundaries.lean) で行動者と盤面を固定し、支払い、登場させる個体、EXの登場条件に使う個体のいずれかを変えた。所定の理由で拒否され、遷移先が存在しないことを示した。 |

## 設計の各段階でどこまで証明したか

| 段階 | 実装と証明 |
| --- | --- |
| 1・2　移動 | [`draws_state` と `draws_perm`](../NarutoCard/Core/Draws.lean) が山札の順序と個体を保存する。[領域間の移動](../NarutoCard/Model/Zones.lean)は移動元・移動先以外を保ち、[`Board.OK.unique`](../NarutoCard/Model/Board.lean) が両者を合わせた重複を排除する。 |
| 3　支払いと数値 | [`pay_spec` と `pay_effect`](../NarutoCard/Game/Payment.lean) で支払える条件、表向きの枚数、指定個体の表裏、領域や相手側の不変性を示した。 |
| 4　準備と手番 | [`init_exists`、`init_spec`、`init_wf`](../NarutoCard/Rules/Init.lean) に加え、[初手とドロー](../NarutoCard/Game/DrawStep.lean)を実際の状態で証明した。[手番が進む条件](../NarutoCard/Game/ActionProof.lean)と次に入力できる人を分けて検査する。 |
| 5　基本行動 | [通常登場](../NarutoCard/Rules/Deployment.lean)、[回復](../NarutoCard/Rules/Recovery.lean)、[攻撃宣言](../NarutoCard/Rules/Declaration.lean)の成功条件と結果を証明した。[ダメージ](../NarutoCard/Rules/CombatProof.lean)はリーダーにDMG、キャラクターに現在のパワーを使う。[戦闘解決](../NarutoCard/Game/CombatStep.lean)では攻撃側が変化せず、中止時には両者の盤面が変化しない。 |
| 6　カード効果 | [`once_boost`](../NarutoCard/Cards/BoostProof.lean) はST01-001の支払い、強化、期限、再使用拒否を扱う。N-001の再使用には別の仮定が要る。[EXの2枚の移動](../NarutoCard/Effects/EXProof.lean)では、先に1枚動かしても残る1枚を移動できる。 |
| 7　応答と勝敗 | [無効化](../NarutoCard/Effects/Resolve.lean)は通し番号で対象を選ぶ。無効化された効果は返金の有無にかかわらず実行しない。[`terminal_stops`](../NarutoCard/Game/Step.lean) が終局後の全入力を扱う。 |
| 8　対戦記録 | [`run_iff`、`replay_spec`、`reachable_wf`](../NarutoCard/Game/Replay.lean) が有限の記録と仕様の一致、到達状態の整合性を示す。[`reachable_progress`](../NarutoCard/Game/Progress.lean) は終局前に選ぶ入力が対応範囲内なら、合法な次の手が存在することを保証する。 |

設計§4の `Covered` は、その入力に必要な判断がすべてそろっていることを表す。既知の違反も含む。[`can_step_iff`](../NarutoCard/Game/Coverage.lean) では、対応範囲内で、かつ必須条件を満たすときに限り遷移があることを証明した。許可・拒否と実行器は同じ[規則](../NarutoCard/Game/Plan.lean)を使うため、本文の読み違いは別途[カード別の例](coverage.md)で検査する。

## 到達した局面で、どの入力を判定できるか

登録番号ごとの成功例から一歩進め、初期状態から任意の手順で到達した局面を調べた。現時点で初期化に成功するのは体験会の進行だけ。勝敗判定を終えて対戦が続いていれば、[どちらにもライフと山札が残っている](../NarutoCard/Game/Live.lean)。選択の途中では選択する人の山札が空になりうるが、[相手は敗北条件を満たしていない](../NarutoCard/Game/ChoiceOpponent.lean)。

| 局面・入力 | 証明した範囲 |
| --- | --- |
| 入力の種類と行動者 | [受け付ける入力の種類や行動者が違う場合](../NarutoCard/Game/Routing.lean)は、カード固有の裁定が未定でも拒否できる。 |
| リフレッシュ、ドロー、終了 | [リフレッシュと終了](../NarutoCard/Game/FixedPhases.lean)は全入力を判定できる。[自動ドロー](../NarutoCard/Game/DrawCoverage.lean)は必要枚数が山札に残っていれば判定でき、不足すると保留になる。 |
| メイン | [通常登場](../NarutoCard/Game/MainCoverage.lean)、[メインの終了](../NarutoCard/Game/FixedPhases.lean)、[サポートのセット](../NarutoCard/Game/SetCoverage.lean)は個体や手番を変えても判定できる。回復はリーダーの回復能力が確認できる場合を扱う。[リーダーの支払い](../NarutoCard/Game/ActivationPayment.lean)と[EX登場後の選択者](../NarutoCard/Game/EXChoice.lean)も検査した。 |
| 攻撃 | [宣言](../NarutoCard/Game/DeclarationCoverage.lean)に必要な疾走の情報、[宣言後](../NarutoCard/Game/PriorityCoverage.lean)に優先権の指定が要る条件、[戦闘](../NarutoCard/Game/CombatCoverage.lean)に必要な対象と数値を特定した。中止済みなら戦闘値は不要。 |
| 応答のパス | [解決順の指定](../NarutoCard/Game/PassCoverage.lean)が必要なのは、2回目のパスで複数の発動が残る場合だけ。[発動を並べ替えても](../NarutoCard/Game/QueueReady.lean)、発動元や支払いは重複しない。 |
| 効果の選択 | [6種類の要求と全ての回答](../NarutoCard/Game/ChoiceCoverage.lean)について判定条件を示した。[名前検索](../NarutoCard/Game/SearchCoverage.lean)と[同一カード検索](../NarutoCard/Game/TwinCoverage.lean)では、山札から該当する個体を出せる場合にだけシャッフルの裁定が要る。[次の手が1つでも存在する条件](../NarutoCard/Game/ChoiceProgress.lean)は、特徴の公開を求められたときに山札が残っていること。 |

メイン能力とEX登場の全入力、サポートの発動と解決については、成功時の性質や個別の手順を証明した。判定に必要な情報を全入力について特定する作業が残る。

## 山札切れで進めなくなる2つの記録

いずれも初期配置から再生できる。現行モデルで終局前に合法な次の手がなくなる例であり、公式の勝敗裁定は保留している。

- [25ターン目のドロー](../NarutoCard/Tests/ShortDraw.lean)では、先攻が初回にN-022で山札から1枚登場させた。99入力を終えると、次に2枚引くところで残りは1枚。追加の裁定を一切仮定せず、どの入力でも遷移できないことを証明した。N-022の登場だけを省くと、2枚を引き切った時点で後攻が勝つ。
- [24ターン目の登場時効果](../NarutoCard/Tests/EmptyReveal.lean)では、後攻がN-022で最後のN-013を登場させた。96入力は同じで、途中判定が未指定なら保留、即時判定なら先攻の勝ち。判定を後回しにすると、N-013の効果で公開するカードがなく、別の対象を選んでも先へ進めない。

このため、全ての到達局面で進行用の入力を判定できるという仮定 `CoversStrategy` は、少なくとも最初の記録の設定では成立しない。設計§7の全カード対応を判断する際は、登録表の件数と合わせて、こうした停止例が解消されたかも確認する。

## 版と仮定を追跡する

[対戦記録](../NarutoCard/Game/Replay.lean)の `config` に、対戦の版、カード一覧の版、個体ごとの番号と版、仮定した裁定を残す。各規則の根拠は[ルール調査](rules-research.md)の次の節で確認できる。

| 調査 | 適用範囲と実装 |
| --- | --- |
| §1　構築と勝敗 | 通常対戦は山札50枚、体験会は30枚。[構築検査](../NarutoCard/Rules/Deck.lean)で体験会に適用した同番号4枚と色の条件は検証上の仮定。山札切れによる[敗北](../NarutoCard/Rules/Victory.lean)は体験会に限る。 |
| §2・3　初期配置と基本行動 | 体験会は手札5枚、後攻のライフ補正は2。最初のターンに1枚、以後は2枚引く。製品版の[`Edition.schedule`](../NarutoCard/Rules/Turn.lean) は未設定。 |
| §4〜7　応答とカード本文 | N系とSP-001は12月版、ST系は公開版。[`Rulings`](../NarutoCard/Model/Catalog.lean) で応答の優先権・解決順・返金・移動先、山札切れの判定時点、疾走、再使用、修正順、同一性、検索後の処理を個別に指定する。初期値はすべて未設定。 |

## 再検査の方法

リポジトリのルートで次を実行する。`lake build` は一般定理と具体例を検査し、プロジェクト内の定理が依存する公理も確認する。カードを追加するときは、登録表と[成功する対戦記録](../NarutoCard/Tests/RegisteredPaths.lean)をそろえ、新しい行動なら拒否例も追加する。

```sh
lake build
lake env lean --stdin <<'LEAN'
import Tests
open NarutoCard.Fixture.Paths
#eval paths.length
#eval (paths.map fun x => x.whole.inputs.length).sum
#print axioms registered_coverage
#print axioms registered_boundary
#print axioms short_draw_stalls
#print axioms delayed_entry_stalls
#print axioms NarutoCard.Reachable.choice_covered_iff
#print axioms NarutoCard.Reachable.any_choice_step_iff
LEAN
```
