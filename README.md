# Formal Verification of the Exact Homogeneous ABP Width of $\mathrm{Perm}_4$

Lean 4 (`v4.36.0`, Mathlib) formalization accompanying the paper *"The exact homogeneous algebraic branching program width of the $4 \times 4$ permanent is six"* (Kyuhwan Jeong, [aiXiv:2612.03875](https://aixiv.online/abs/2612.03875)). The module `PaperIThm69` formalizes Theorem 6.9 of the author's earlier paper *"A border lower bound of $n+1$ for the homogeneous ABP width of the permanent"* (aiXiv:2612.03219).

## Main Result
`exactWidthSixTarget : ExactWidthSixTarget` (in `Perm4/ExactWidthSix.lean`): the generic $4 \times 4$ permanent over $\mathbb{C}$ has a homogeneous width-6 ABP, and no homogeneous ABP of width $w \le 5$. Here a width-$w$ ABP is the uniform-width, four-layer homogeneous model `HasHomogeneousABP4 w` defined in `Perm4.lean` (row vector of linear forms, two $w \times w$ matrices of linear forms, column vector of linear forms).

## Requirements
- [elan](https://github.com/leanprover/elan) (Lean version manager; toolchain is pinned in `lean-toolchain`)

## Reproducing the Verification
```bash
lake exe cache get
lake build Perm4 Perm4.ExactWidthSix Perm4.UpperBound
lake build Perm4.S3.R0 Perm4.S3.R1 Perm4.S3.R2 Perm4.S3.R3
```
`Perm4.ExactWidthSix` imports the remaining modules (`PaperIThm69`, the `S1.PartA_Case2_Mixed` / `S1.PartB_PureX_*` files, `S2.Prop43_Full`, `S2.Prop43_Theorem`, the `Bridge*` files and `S3.Prop45.*`), so the commands above build every file in the repository.

To check the axioms of the main theorem:
```lean
import Perm4.ExactWidthSix
#print axioms exactWidthSixTarget
```

## Axiom Audit
All core theorems depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `axiom`, or `admit`:
- `exactWidthSixTarget` (Exact width 6: width-6 upper bound and no width $\le 5$)
- `not_hasHomogeneousABP4_five` (No homogeneous width-5 ABP for $\mathrm{Perm}_4$)
- `hasHomogeneousABP4_of_le_five` (Padding: width $w \le 5$ lifts to width 5)
- `Perm4.width6_abp_computes_perm4` (Width-6 upper bound)
- `Perm4.PaperIThm69.paperI_thm69_no_width5_T` (No width-5 factorization of $T$)
- `Perm4TheoremC.width5_block_impossible_of_koszul` (S1: Theorem A / Koszul obstruction)
- `Perm4TheoremC.case3a_final_residual_impossible` (S1: Theorem C / residual sign clash)
- `Perm4S2.prop43_six_dim_subspace_F8_zero` (S2: Proposition 4.3 / 6-spaces in $\{F_8 = 0\}$)
- `Perm4S2.gap2_V4_no_width5` (S2: Proposition 4.4 / $V_4$ slice obstruction)
- `Perm4.S3.prop4_5_case33_contradiction` (S3: Proposition 4.5 / orthogonal kernel contradiction, case (3,3))
- `Perm4.S3.Prop45.prop45` (S3: Proposition 4.5, all cases)
- `Perm4.BridgeIndep.false_of_indep` (Bridge from the width-5 normal form to Propositions 4.3–4.5)
