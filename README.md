# Lucchini’s finite-group conjecture in Lean 4

[![Lean verification](https://github.com/porarrirr/lucchini-20-49/actions/workflows/lean.yml/badge.svg)](https://github.com/porarrirr/lucchini-20-49/actions/workflows/lean.yml)

Kourovka Notebook 20.49 の問いは、任意の有限群に、その群と同じ指数を持つ2生成部分群が存在するかどうかです。[研究の親Issue](https://github.com/porarrirr/lucchini-20-49/issues/1)

[Lucchini/Target.lean](Lucchini/Target.lean) は [Formal Conjectures の固定リビジョン](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Kourovka/20_49.lean) の主定理文をそのまま収録しています。名前空間と名前を保ち、証明ボディが必要にならないよう `Prop` として定義しています。Lean と Mathlib は同じ上流リビジョンに合わせています。

## ビルドと検証

[Elan](https://lean-lang.org/install/) と Python 3.9 以降を用意して、リポジトリのルートで実行します。

```sh
lake exe cache get
python3 scripts/verify.py
```

スクリプトはソースを検査し、Lakeで全モジュールをビルドし、`leanchecker` で各モジュールを再検証します。宣言が依存する公理は `propext`、`Classical.choice`、`Quot.sound` のみ許可します。PRと `main` のCIも同じコマンドを実行します。

完了時は `Lucchini/Result.lean` に次のどちらか一つを提出します。型はこの表記のとおりに指定してください。

- `Lucchini.Result.proof : Kourovka.«20.49».kourovka_20_49`
- `Lucchini.Result.refutation : ¬ Kourovka.«20.49».kourovka_20_49`

最終結果の確認には、クリーンなチェックアウトで依存キャッシュを取得した後に `python3 scripts/verify.py --require-result` を実行します。このフラグは最終定理の提出前には失敗します。通常のCIは研究途中でも実行でき、未解決の場合は `Kourovka 20.49: open` と出力します。

## 研究に参加する

[AGENTS.md](AGENTS.md) に Issue の引き受け方、PRの粒度、引き継ぎ、完了判定をまとめています。[BBFM7からの改善点](research/lessons.md)

## 状況と検証コスト

[STATUS.md](STATUS.md) が研究の入口です。証明義務、選定経路で未確認の依存関係、経路外の候補を [証明グラフ](research/proof_graph.json) から生成します。グラフを変更したら `python3 scripts/generate_status.py` を実行します。CIは登録されたLean定理の出所と、接続済みと記録した定理間の参照を検証します。

PRと `main` ではプロジェクトのビルド成果物を持ち越さずに検証します。毎週月曜の定期実行と手動実行では、各モジュールを既にビルド済みの依存の上で個別に再コンパイルし、実時間、ピークRSS、直接・推移的なインポート数をActionsサマリーに出します。同じ計測をローカルで実行できます。大きな変更の試行時は `benchmark.py` の引数で対象モジュールを絞れます。

```sh
python3 scripts/verify.py --report .lake/imports.json
python3 scripts/benchmark.py
```
