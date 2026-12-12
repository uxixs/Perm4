import Perm4
import Perm4.OuterNormalization
import Perm4.PaperIThm69
import Perm4.Bridge32ToThmC
import Perm4.BridgeIndep

/-!
# Exact homogeneous ABP width of `Perm₄` is six

* padding: width `w ≤ 5` lifts to width 5;
* Theorem 5.2: no homogeneous width-5 ABP for `Perm₄`;
* Theorem 6.1: `ExactWidthSixTarget`.
-/

open scoped BigOperators

private def padVec5 (w : ℕ) (f : Fin w → Perm4Coefficients) :
    Fin 5 → Perm4Coefficients := fun x =>
  if h : x.val < w then f ⟨x.val, h⟩ else perm4ZeroCoefficient

private def padMat5 (w : ℕ) (M : Matrix (Fin w) (Fin w) Perm4Coefficients) :
    Matrix (Fin 5) (Fin 5) Perm4Coefficients := fun i j =>
  if hi : i.val < w then
    if hj : j.val < w then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else perm4ZeroCoefficient
  else perm4ZeroCoefficient

private lemma sum_fin5_castLE_zero {w : ℕ} (hlt : w < 5) (g : Fin 5 → Perm4Poly)
    (hg : ∀ x : Fin 5, ¬ x.val < w → g x = 0) :
    (∑ x : Fin 5, g x) = ∑ i : Fin w, g ⟨i.val, by omega⟩ := by
  have hpart :
      (∑ x : Fin 5, g x) =
        (∑ x ∈ Finset.univ.filter (fun x : Fin 5 => x.val < w), g x) +
          ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬ x.val < w), g x := by
    rw [Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : Fin 5 => x.val < w)]
  have hzero :
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬ x.val < w), g x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => hg x ?_
    exact (Finset.mem_filter.mp hx).2
  have hlt_sum :
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 => x.val < w), g x) =
        ∑ i : Fin w, g ⟨i.val, by omega⟩ := by
    refine Finset.sum_bij (s := Finset.univ.filter (fun x : Fin 5 => x.val < w))
      (t := Finset.univ) (f := g) (g := fun i : Fin w => g ⟨i.val, by omega⟩)
      (i := fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun x hx => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        have hx₁' := (Finset.mem_filter.mp hx₁).2
        have hx₂' := (Finset.mem_filter.mp hx₂).2
        ext
        exact Fin.mk.inj h)
      (fun i _ => ⟨⟨i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun x hx => rfl)
  rw [hpart, hzero, add_zero, hlt_sum]

theorem hasHomogeneousABP4_of_le_five
    {w : ℕ} (hw : w ≤ 5)
    (h : HasHomogeneousABP4 w genericPerm4) :
    HasHomogeneousABP4 5 genericPerm4 := by
  rcases Nat.eq_or_lt_of_le hw with rfl | hlt
  · exact h
  · rcases h with ⟨u, v, A, B, hval⟩
    refine ⟨padVec5 w u, padVec5 w v, padMat5 w A, padMat5 w B, ?_⟩
    rw [← hval]
    simp only [abp4Value]
    rw [sum_fin5_castLE_zero hlt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin5_castLE_zero hlt]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_fin5_castLE_zero hlt]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [padVec5, padMat5, i.isLt, j.isLt, k.isLt]
        · intro k hk
          simp [padVec5, padMat5, hk, linearPolynomial_zero]
      · intro j hj
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [padVec5, padMat5, hj, linearPolynomial_zero]
    · intro i hi
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp [padVec5, padMat5, hi, linearPolynomial_zero]

private theorem false_of_normalForm5
    (N : Perm4.Bidegree.NormalForm5 ℂ)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1)
    (hμ1 : N.μ₀.IsHomogeneous 1)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (ha0 : ∀ r, (N.a₀ r).IsHomogeneous 1)
    (hb0 : ∀ r, (N.b₀ r).IsHomogeneous 1)
    (habp : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 ℂ) :
    False := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  by_cases hℓ0 : N.ℓ₀ = 0
  · by_cases hμ0 : N.μ₀ = 0
    · exact Perm4.PaperIThm69.cor32_both_zero_impossible h2 N hA0 hB0 ha0 hb0 habp hℓ0 hμ0
    · exact Perm4.Bridge32ToThmC.cor32_ell_zero_mu_ne_impossible h2 N hA0 hB0 hμ1 habp hℓ0 hμ0
  · by_cases hdep : N.μ₀ = 0 ∨ ∃ lam : ℂ, lam ≠ 0 ∧ N.μ₀ = MvPolynomial.C lam * N.ℓ₀
    · exact Perm4.Bridge32ToThmC.cor32_one_zero_or_prop_impossible h2 N hA0 hB0 hℓ1 habp hℓ0 hdep
    · -- ℓ₀, μ₀ linearly independent: Prop 4.3 trichotomy + Prop 4.5 (`BridgeIndep`)
      exact Perm4.BridgeIndep.false_of_indep h2 N hℓ1 hμ1 hA0 hB0 ha0 hb0 habp hℓ0
        (fun h0 => hdep (Or.inl h0)) (fun hex => hdep (Or.inr hex))

theorem not_hasHomogeneousABP4_five :
    ¬ HasHomogeneousABP4 5 genericPerm4 := by
  intro ⟨u, v, A, B, hval⟩
  have habp :
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (∑ m : Fin 16, MvPolynomial.C (u i m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (A i j m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (B j k m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (v k m) * MvPolynomial.X m) : MvPolynomial (Fin 16) ℂ) =
      Perm4.OuterNorm.permN (Perm4.OuterNorm.varMat16 ℂ) := by
    have hperm : genericPerm4 = Perm4.OuterNorm.permN (Perm4.OuterNorm.varMat16 ℂ) := by
      rfl
    simpa [abp4Value, linearPolynomial, genericPerm4, perm4, genericMatrix4,
      Perm4.OuterNorm.permN, Perm4.OuterNorm.varMat16] using hval.trans hperm
  obtain ⟨N, hN_abp, hℓ1, hμ1, hA0, hB0, ha0, hb0⟩ :=
    Perm4.OuterNorm.exists_normalForm5_of_width5_genericPerm4 u v A B habp
  exact false_of_normalForm5 N hℓ1 hμ1 hA0 hB0 ha0 hb0 hN_abp

theorem exactWidthSixTarget : ExactWidthSixTarget := by
  refine ⟨hasHomogeneousABP4_width6, ?_⟩
  intro w hw h
  exact not_hasHomogeneousABP4_five (hasHomogeneousABP4_of_le_five hw h)
