# Formal Verification of Exact Width-5 ABP Obstructions for $\mathrm{Perm}_4$

Lean 4 (`v4.36.0`, Mathlib) formalization accompanying the paper *"Exact Width-Five Algebraic Branching Programs for the $4 \times 4$ Permanent"*.

## Requirements
- [elan](https://github.com/leanprover/elan) (Lean version manager; toolchain is pinned in `lean-toolchain`)

## Reproducing the Verification
```bash
lake exe cache get
lake build Perm4
lake build Perm4.S3.R0 Perm4.S3.R1 Perm4.S3.R2 Perm4.S3.R3
```

## Axiom Audit
All core theorems depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `axiom`, or `admit`:
- `Perm4.width6_abp_computes_perm4` (Width-6 upper bound)
- `Perm4.PaperIThm69.paperI_thm69_no_width5_T` (No width-5 factorization of $T$)
- `Perm4TheoremC.width5_block_impossible_of_koszul` (S1: Theorem A / Koszul obstruction)
- `Perm4TheoremC.case3a_final_residual_impossible` (S1: Theorem C / residual sign clash)
- `Perm4S2.prop43_six_dim_subspace_F8_zero` (S2: Proposition 4.3 / 6-spaces in $\{F_8 = 0\}$)
- `Perm4S2.gap2_V4_no_width5` (S2: Proposition 4.4 / $V_4$ slice obstruction)
- `Perm4.S3.prop4_5_case33_contradiction` (S3: Proposition 4.5 / orthogonal kernel contradiction)
