# A Lean 4 refutation of Kourovka Notebook Problem 20.49

[![Lean verification](https://github.com/porarrirr/lucchini-20-49/actions/workflows/lean.yml/badge.svg)](https://github.com/porarrirr/lucchini-20-49/actions/workflows/lean.yml)

**Kourovka Notebook 20.49 への答えは「いいえ」です。** この証明は、指数120の有限群で、どの2元が生成する部分群も指数120を持たない反例を構成します。ここでの指数は、群の要素の位数の最小公倍数です。[元の問題](https://arxiv.org/html/1401.0300v51#S20) · [研究の親Issue](https://github.com/porarrirr/lucchini-20-49/issues/1)

[Lucchini/Target.lean](Lucchini/Target.lean) は [Formal Conjectures の固定リビジョン](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/Kourovka/20_49.lean) の主定理文をそのまま収録しています。名前空間と名前を保ち、証明ボディが必要にならないよう `Prop` として定義しています。

最終定理は [Lucchini/Result.lean](Lucchini/Result.lean) の `Lucchini.Result.refutation : ¬ Kourovka.«20.49».kourovka_20_49` です。[反例証明書と構成の説明](research/certificates/crown-g0-v1/README.md)に再現手順があります。Lean が検証するのは反例の証明書であり、証明書を発見した探索の全過程ではありません。

## ビルドと検証

[Elan](https://lean-lang.org/install/) と Python 3.9 以降を用意して、リポジトリのルートで実行します。ローカルと CI は、`lean-toolchain` に指定した Lean v4.36.0 と、`lake-manifest.json` に固定した Mathlib v4.36.0 を使用します。

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --require-result
```

スクリプトは全モジュールをビルドし、各モジュールと最終定理の依存を Lean カーネルで再検査します。最終定理が使う公理は `propext`、`Classical.choice`、`Quot.sound` のみです。

## 検証記録と配布

- [本体の GitHub Actions 監査](https://github.com/porarrirr/lucchini-20-49/actions/runs/48106941890)では、反証 PR のコミット `a90b0fd` の Lean ビルドとカーネル再検査が通過しました。
- [Palomar 用スナップショット `c8c7ea0`](https://github.com/porarrirr/lucchini-20-49/tree/c8c7ea03c15739670095221b712fd063f0a9aa13)では、Comparator が [Challenge](https://github.com/porarrirr/lucchini-20-49/blob/c8c7ea03c15739670095221b712fd063f0a9aa13/Challenge.lean) と [Solution](https://github.com/porarrirr/lucchini-20-49/blob/c8c7ea03c15739670095221b712fd063f0a9aa13/Solution.lean) を照合し、Lean・con-ron・NanoDa が通過しました。[公式事前検証](https://github.com/porarrirr/lucchini-20-49/actions/runs/48113982729)の結果であり、Palomar への登録や査読を意味しません。
- [GitHub Releases](https://github.com/porarrirr/lucchini-20-49/releases) は、証明のソース、反例証明書、機械検証レポートと SHA-256 チェックサムの配布先です。レポートの `source.commit` は Palomar 用スナップショットの SHA です。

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
