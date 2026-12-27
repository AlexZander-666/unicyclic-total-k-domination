# Total {k}-domination on unicyclic graphs for all integer demands

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology  
Corresponding author Xiaojuan Luo · Version 1.0.0

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Reproduction](checks/README.md) · [Declaration types and axioms](evidence/types.log)

For a finite simple connected graph with one cycle, give each vertex one integer label between 0 and k. Every open neighborhood must receive at least k. Let γ(k) be the minimum total weight. One ordered elimination gives t forced columns and d surviving blocks, each with m columns. The exact formula is

**γ(k) = tk + d⌈mk/2⌉ = kγ(1) − q⌊k/2⌋**, where q = d(m mod 2).

The same record works for every positive integer k. Equality at demand two is equivalent to equality at all demands. If it fails, reversing the eliminations supplies an optimal baseline and a strictly lighter labeling at two on the same graph. The paper describes earlier results for cycles, pans, trees and a balanced subfamily. It treats arbitrary attachments and makes no priority claim.

## Proof and verification

The claim key is `unicyclic-total-k`. The canonical Lean proposition is `Uni61.Claim` and the theorem is `Uni61.unicyclic`. The full open-neighborhood translation uses `Original.backtranslate`. All thirteen original modules were built from source and replayed individually. No external computational certificate is needed. The Python examples illustrate the proof and are outside the kernel guarantee.

- [Fixed source S](https://github.com/AlexZander-666/unicyclic-total-k-domination/blob/6e89c51780732cfc7c9f0aec795af038aeb1eb14/lean/Final61.lean) and [finite labels](https://github.com/AlexZander-666/unicyclic-total-k-domination/blob/6e89c51780732cfc7c9f0aec795af038aeb1eb14/lean/Original61.lean)
- [Verification V](https://github.com/AlexZander-666/unicyclic-total-k-domination/blob/da0bb89adb05440ad553b63c056ce7b93d984154/evidence/run.json), [build](https://github.com/AlexZander-666/unicyclic-total-k-domination/blob/da0bb89adb05440ad553b63c056ce7b93d984154/evidence/build.log) and [kernel replay](https://github.com/AlexZander-666/unicyclic-total-k-domination/blob/da0bb89adb05440ad553b63c056ce7b93d984154/evidence/kernel.log)

Repository `AlexZander-666/unicyclic-total-k-domination` · Object `unicyclic-total-k-domination-v1.0.0` · Manuscript `paper/main.pdf` · Source `paper/main.tex`

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code is licensed under [Apache 2.0](LICENSE). The [notice](NOTICE) distinguishes third-party dependencies.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
