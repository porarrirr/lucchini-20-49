# Lucchini’s finite-group conjecture in Lean 4

[![Lean verification](https://github.com/porarrirr/lucchini-20-49/actions/workflows/lean.yml/badge.svg)](https://github.com/porarrirr/lucchini-20-49/actions/workflows/lean.yml)

Kourovka Notebook 20.49 の問いは、任意の有限群に、その群と同じ指数を持つ2生成部分群が存在するかどうかです。[研究の親Issue](https://github.com/porarrirr/lucchini-20-49/issues/1)

[Lucchini/Target.lean](Lucchini/Target.lean) は [Formal Conjectures の固定リビジョン](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Kourovka/20_49.lean) の主定理文をそのまま収録しています。名前空間と名前を保ち、証明ボディが必要にならないよう `Prop` として定義しています。

## Mathematical scope

Kourovka Notebook Problem 20.49, posed by Andrea Lucchini, asks whether
every finite group contains a two-generated subgroup with the same
exponent. Here exponent means the least common multiple of the element
orders, not the index of a subgroup. The [Challenge](Challenge.lean)
negates the question as stated in Formal Conjectures, with no extra
hypotheses. The [Solution](Solution.lean) verifies a witness of exponent
120: for every pair of its elements, the subgroup they generate has
exponent different from 120.

The [Kourovka Notebook](https://arxiv.org/html/1401.0300v51#S20) records
a positive answer for finite soluble groups. Formal Conjectures also
records the three-generator variant, citing
[Detomi and Lucchini (2013)](https://doi.org/10.1112/jlms/jds076).
Neither variant is contradicted. See also the
[literature notes](research/literature.md). The counterexample construction
was developed in this project, but we have not established novelty.

Lean checks the finite certificate, not the search that found it. The
[certificate notes](research/certificates/crown-g0-v1/README.md) describe
the construction and its checks. The solution uses only `propext`,
`Quot.sound`, and `Classical.choice`; the placeholder in the Challenge
does not enter the Solution proof. [The metadata](formalization.yaml)
records authorship, AI assistance, and the lack of an independent human
review. The source is available under the [Apache-2.0 licence](LICENSE).

## ビルドと検証

このブランチは Palomar への登録用です。`Challenge.lean` に元の命題の否定を記載し、`Solution.lean` で同じ命題を証明します。両者の照合は、Linux で bubblewrap を用意して `lake exe cache get` と `lake comparator` を実行します。

以下は、元の研究ブランチで使う検証手順です。

[Elan](https://lean-lang.org/install/) と Python 3.9 以降を用意して、リポジトリのルートで実行します。ローカルと CI は、`lean-toolchain` に指定した Lean v4.36.0 と、`lake-manifest.json` に固定した Mathlib v4.36.0 を使用します。

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

スクリプトはソースを検査し、Lakeで全モジュールをビルドし、`leanchecker` で各モジュールを再検証します。宣言が依存する公理は `propext`、`Classical.choice`、`Quot.sound` のみ許可します。PRと `main` のCIも同じコマンドを実行します。

完了時は `Lucchini/Result.lean` に次のどちらか一つを提出します。型はこの表記のとおりに指定してください。

- `Lucchini.Result.proof : Kourovka.«20.49».kourovka_20_49`
- `Lucchini.Result.refutation : ¬ Kourovka.«20.49».kourovka_20_49`

最終結果の確認には、クリーンなチェックアウトで依存キャッシュを取得した後に `python3 scripts/verify.py --require-result` を実行します。最終定理がある場合は、依存を含めて空のカーネル環境から再検証します。このフラグは最終定理の提出前には失敗します。通常のCIは研究途中でも実行でき、未解決の場合は `Kourovka 20.49: open` と出力します。

## 研究に参加する

[AGENTS.md](AGENTS.md) に Issue の引き受け方、PRの粒度、引き継ぎ、完了判定をまとめています。[BBFM7からの改善点](research/lessons.md)

## 状況と検証コスト

[STATUS.md](STATUS.md) が研究の入口です。証明義務、選定経路で未確認の依存関係、経路外の候補を [証明グラフ](research/proof_graph.json) から生成します。グラフを変更したら `python3 scripts/generate_status.py` を実行します。CIは登録されたLean定理の出所と、接続済みと記録した定理間の参照を検証します。

PRと `main` ではプロジェクトのビルド成果物を持ち越さずに検証します。PRでは重複を除いた直接・推移的なインポート数をActionsサマリーに出します。毎週月曜の定期実行と手動実行では、これらに加えてコンパイル時間とピークRSSを計測します。

ローカルでは以下のコマンドで指定モジュールだけを計測できます。Lakeが現在の依存とコンパイル設定を準備し、同じ試行で得た成果物から依存数を集計します。計測時間はLeanプロセスの実時間です。モジュール指定を省くと全モジュールを対象にします。

```sh
python3 scripts/benchmark.py Lucchini.Research.Exponent
```

検証基盤と最終定理の変更には、承認者を指定する `CODEOWNERS` を設けています。保守PRを作成するときは、PR作成者と別の指定承認者がレビューできるようにしてください。
