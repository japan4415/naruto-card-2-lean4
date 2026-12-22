# naruto-card-2-lean4

NARUTOカードゲームのルールをLean 4の命題と計算で検証する。対象は2026年12月の体験会と公開カード。**段階1〜8の証明は、ここに記述した規則とカード定義が対象**。製品版の全カードと全裁定の網羅性は未確認。

[ルール調査と出典](docs/rules-research.md) · [設計と証明目標](docs/design.md) · [設計と実装の照合結果](docs/design-review.md) · [登録カード](NarutoCard/Cards/Registry.lean) · [カードごとの検証範囲](docs/coverage.md) · [対戦記録の検査例](NarutoCard/Tests/Integrated.lean) · [ブラウザ対戦の設計と画面案](docs/playmat-ui-design.md) · [カード画像の出典と確認](docs/card-images.md)

## ブラウザで遊ぶ

[オンライン対戦卓を開く](https://kagefusha.discord.jp/)。練習はログイン不要。オンラインでは両者とも[パスキーでログイン](web/README.md#パスキーでログインする)する。「通信対戦」からロビーを作って待つか、募集中のロビーを選ぶ。知人だけで遊ぶときは「招待のみ」を選び、リンクを対戦相手に渡す。対戦中はホストのタブを開いたままにする。体験会の検証用デッキで遊ぶ非公式の試作版。ホストは両者の手札と山札を保持するため、知人同士で使う。

手元で起動する場合は次の手順を使う。

```sh
cd web
lake exe publish
node server.js
```

[対戦卓](http://127.0.0.1:4173/)を開くと、シャッフルした初手5枚の確認から練習が始まる。カットインを試すときは「新しい練習」から「カットインの練習」を選ぶ。ホストのWeb WorkerでLeanの判定を実行する。必要な環境、別端末からの接続方法、検証用の仮定は[ブラウザ版の手順](web/README.md)を参照。

## 検証する

Leanのバージョンは [lean-toolchain](lean-toolchain) で固定している。ElanとLakeが使える環境で、リポジトリのルートから実行する。

```sh
lake build
```

ライブラリと [Tests.lean](Tests.lean) をビルドし、具体例、一般定理、公理への依存を検査する。許可する公理は `propext`、`Classical.choice`、`Quot.sound`。依存検査の件数にはLeanが自動生成した定理も含まれる。

次の例では照合対象のうち未登録の番号が `["N-011"]`、強化後の対キャラクターダメージが `11` となる。

```sh
lake env lean --stdin <<'LEAN'
import NarutoCard
open NarutoCard

#eval Cards.omissions ["N-001", "N-011", "N-022"]
#eval damage ((Offense.mk 2 8).boost 3) .character
#print axioms step_sound
#print axioms reachable_wf
LEAN
```

## どこまで証明したか

| 段階 | 主な入口 | 検査する性質 |
| --- | --- | --- |
| 1 | [Draws](NarutoCard/Core/Draws.lean) | 先頭から引ける回数と順序、個体の保存 |
| 2 | [Zones](NarutoCard/Model/Zones.lean) | 指定した個体の移動と置換、無関係な領域の不変性 |
| 3 | [Chakra](NarutoCard/Rules/Chakra.lean)・[Damage](NarutoCard/Rules/Damage.lean) | 表裏、二重支払いの拒否、DMGとパワーの区別 |
| 4 | [Deck](NarutoCard/Rules/Deck.lean)・[Init](NarutoCard/Rules/Init.lean)・[Turn](NarutoCard/Rules/Turn.lean) | 構築、配布、引き直し、初期化の存在・同値・整合性、手番交代 |
| 5 | [Edit](NarutoCard/Game/Edit.lean)・[Main](NarutoCard/Rules/Main.lean)・[Attack](NarutoCard/Rules/Attack.lean) | 登場、回復、攻撃とKOを構成する操作の保存条件 |
| 6 | [Power](NarutoCard/Effects/Power.lean)・[Leader](NarutoCard/Effects/Leader.lean)・[EX](NarutoCard/Effects/EX.lean) | 強化の期限、使用回数、選択、検索、EX登場 |
| 7 | [Resolve](NarutoCard/Effects/Resolve.lean)・[Victory](NarutoCard/Rules/Victory.lean)・[Step](NarutoCard/Game/Step.lean) | 応答と解決、勝敗、遷移と拒否の根拠、終局後の停止 |
| 8 | [Replay](NarutoCard/Game/Replay.lean)・[Progress](NarutoCard/Game/Progress.lean) | 有限記録の双方向の一致、到達可能な盤面の整合性、前提付きの進行可能性 |

[Plan](NarutoCard/Game/Plan.lean) に前提と結論を書く。帰納的な許可・拒否と実行器を同じ規則から導くため、両者の一致を示せても、規則自体の読み違いは検出できない。カード本文との照合と境界例も必要になる。

`step` は成功時だけ新しい盤面を返す。`illegal` は既知の前提違反、`unresolved` は裁定待ち、`unsupported` は未登録データや未対応の処理を表す。`reachable_progress` は、終局前の到達可能な盤面で、次に選ぶ入力が対応範囲内なら合法な遷移先が存在することを示す。保留中の操作の前提は `pending_ready` で盤面の整合性から導く。対戦や効果の連鎖が必ず終わるとは主張しない。

[全入力の定理](NarutoCard/Game/InputCoverage.lean)では、到達した各局面で入力を判定できる条件と、その手が成功する条件を証明した。[行動が許可されれば勝敗判定と整合性検査も通る](NarutoCard/Game/ActionCompletion.lean)。[対戦記録の再生条件](NarutoCard/Game/RecordCriteria.lean)と[最初に失敗した手の特定](NarutoCard/Game/RecordFailure.lean)にも使える。

[次の手がある条件](NarutoCard/Game/AnyStep.lean)には、[パスが保留されてもサポートを追加発動できる例](NarutoCard/Tests/AlternativeReply.lean)が含まれる。山札切れについては、[2枚引くところで1枚しか残っていない例](NarutoCard/Tests/ShortDraw.lean)と、[最後の1枚を登場させて次のカードを公開できない例](NarutoCard/Tests/EmptyReveal.lean)を、初期配置からの記録で検査している。

次のコマンドで、登録番号ごとの入力数と、記録の検証に使った公理を確認できる。自動処理と選択もそれぞれ1入力に数える。

```sh
lake env lean --stdin <<'LEAN'
import Tests
open NarutoCard.Fixture.Paths
#eval paths.map fun x => (x.number, x.whole.inputs.length)
#print axioms registered_coverage
#print axioms registered_replay
#print axioms NarutoCard.Reachable.step_iff_known
#print axioms NarutoCard.Reachable.any_step_iff
LEAN
```

## 公開前の情報を扱う

- 現在は体験会版21番号、スタートデッキのリーダー3番号、登場カードSP-001を登録。[対戦記録の定理](NarutoCard/Tests/RegisteredPaths.lean) `Fixture.Paths.registered_coverage` は各番号について、初期配置から使用と解決まで進む手順の存在と、その記録中の全入力に対する `Covered` を示す。掲載元が画像補完を明記したN-011は保留。印刷値や能力の一部だけを扱うカードもある。
- [体験会の統合例](NarutoCard/Tests/Integrated.lean)は同番号4枚以内で30枚ずつを仮に配分し、チャクラの番号はテスト用に用意した。キャラクターと手札の上限はモデルに設定していない。公開されていない製品版の準備手順には体験会の値を流用しない。
- [Rulings](NarutoCard/Model/Catalog.lean) で初回の疾走、倍化と加算、最初の応答者、複数発動の解決順、無効化時の支払いなどを個別に仮定できる。指定が必要になった時点で未指定なら処理を保留する。対戦記録には設定と入力列を一緒に保持する。
- ブラウザでは1端末での練習とWebRTCの招待対戦ができる。[対戦卓の設計](docs/playmat-ui-design.md)と[設計に対する検査結果](docs/playmat-ui-review.md)に、伏せ札の扱いと再接続の検査範囲をまとめた。

新しいカードを加えるときは、調査記録に出典と版を追記し、共通操作と証明を追加してからカードを登録する。代表局面、対象やコストが不適切な例、解決後の状態を検査し、追加モジュールを `NarutoCard.lean` または `Tests.lean` のインポートに含める。公式一覧公開後は番号の差分に加え、全能力と到達可能な入力の対応範囲を再検証する。
