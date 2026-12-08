# BBFM7から引き継ぐこと

- **最終定理を最初に固定する。** BBFM7では複数の部分結果を固定された終端定理に統合した。今回は最初から命題を固定し、終端定理の型と出所を自動検査する。通常のビルドが成功したときも、最終定理がなければ監査の出力は `open` になる。[BBFM7の統合記録](https://github.com/porarrirr/bbfm7-research/blob/7394d6f7fbad0ed1e1dec83e082338f3215030d9/research/BBFM7/notes/final-integrated-verification.md)
- **合流前の検証とクリーンな再現を区別する。** BBFM7の初回統合は既存のコンパイル済み成果物を再利用し、統合記録にクリーンビルドが未検証であることが明記された。今回はCIに依存パッケージのキャッシュを使い、プロジェクト自身は実行ごとにソースからビルドする。最終結果にはコミットと再検証コマンドを添える。[BBFM7の統合記録](https://github.com/porarrirr/bbfm7-research/blob/7394d6f7fbad0ed1e1dec83e082338f3215030d9/research/BBFM7/notes/final-integrated-verification.md)
- **大きな計算は早期に分割する。** BBFM7では、再検証の中断後に依存を絞り、メモリ負荷が大きいチェックポイントを分割した。今回は大規模な計算を始める前に代表ケースの費用を測り、必要になった時点で独立に検証できる区間へ分ける。[依存の縮小と再開](https://github.com/porarrirr/bbfm7-research/commit/898126892fced5476e5ae79d95f3f404db2bbfe9) · [高メモリ区間の分割](https://github.com/porarrirr/bbfm7-research/commit/13c03ce9)
- **進捗と重複を同じIssueで把握する。** BBFM7の記録方式から、具体的な差分、証拠、次の一手を残す習慣を引き継ぐ。今回はタスクごとのIssueとPRに集約する。独立検証を意図したときは事前に範囲を宣言し、既に受け入れ条件を満たした作業に気づいたら未解決のタスクへ移る。[BBFM7のエージェント手順](https://github.com/porarrirr/bbfm7-research/blob/13c03ce9/AGENTS.md)
