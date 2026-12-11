import Mathlib
import Perm4.S2.Prop44_Full
import Perm4.S2.Prop44_Part1_and_Ranks
import Perm4.S2.Prop44_Rk1Closure
import Perm4.S3.QIrred
import Perm4.S3.KerSpan
import Perm4.S3.Case33I

open Matrix BigOperators MvPolynomial

namespace Perm4S2

noncomputable section

section Helpers

variable {K : Type*} [Field K]

/-- Permutation mapping `Perm4S2.R6S` (`0↦y₄, 1↦x₃, 2↦x₄, 3↦y₃, 4↦y₁, 5↦y₂`)
    to `GapB.QIrred.P6` (`0↦X3, 1↦X4, 2↦Y1, 3↦Y2, 4↦Y3, 5↦Y4`). -/
def s2ToS3Equiv : Equiv.Perm (Fin 6) where
  toFun := ![5, 0, 1, 4, 2, 3]
  invFun := ![1, 2, 4, 5, 3, 0]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

lemma TMat_S_map_s2ToS3 :
    (TMat_S K).map (MvPolynomial.rename s2ToS3Equiv) =
      GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
        GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [TMat_S, UMat, MMat, Matrix.fromBlocks, Matrix.vecMulVec,
          finSumFinEquiv, Fin.addCases, s2ToS3Equiv,
          GapB.KerSpan.TMat, GapB.KerSpan.qExpr,
          GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
          GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] <;>
    ring

lemma TMat_S_transpose : (TMat_S K)ᵀ = TMat_S K := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, TMat_S, UMat, MMat, Matrix.fromBlocks, Matrix.vecMulVec,
          finSumFinEquiv, Fin.addCases] <;>
    first | rfl | ring

/-- Convert a degree-1 homogeneous polynomial in `P6 K` to `GapB.QIrred.LinForm K`. -/
def linFormOfHomog1 (p : GapB.QIrred.P6 K) : GapB.QIrred.LinForm K :=
  ⟨p.coeff (Finsupp.single 0 1), p.coeff (Finsupp.single 1 1),
   p.coeff (Finsupp.single 2 1), p.coeff (Finsupp.single 3 1),
   p.coeff (Finsupp.single 4 1), p.coeff (Finsupp.single 5 1)⟩

lemma linForm_toPoly_isHomogeneous (L : GapB.QIrred.LinForm K) :
    L.toPoly.IsHomogeneous 1 := by
  unfold GapB.QIrred.LinForm.toPoly GapB.QIrred.X3 GapB.QIrred.X4
    GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4
  refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact (isHomogeneous_X K _).C_mul _

lemma linFormOfHomog1_toPoly (p : GapB.QIrred.P6 K) (hp : p.IsHomogeneous 1) :
    (linFormOfHomog1 p).toPoly = p := by
  apply MvPolynomial.ext; intro d
  by_cases hdeg : (d.weight 1 : ℕ) = 1
  · have hsum : ∑ i ∈ d.support, d i = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    have ⟨m, hm⟩ : d.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
    have hpos : 1 ≤ d m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hsub : d.support = {m} := by
      ext k; simp only [Finset.mem_singleton]; constructor
      · intro hk; by_contra hkm
        have hkpos : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
        have hpair : ({m, k} : Finset (Fin 6)) ⊆ d.support := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun i => d i) hpair
        simp [Finset.sum_pair (Ne.symm hkm)] at hle; omega
      · rintro rfl; exact hm
    have hdm : d m = 1 := by simpa [hsub] using hsum
    have hd_eq : d = Finsupp.single m 1 := by
      ext k; by_cases hkm : k = m
      · subst hkm; simp [hdm]
      · rw [Finsupp.notMem_support_iff.mp (by simp [hsub, hkm]), Finsupp.single_eq_of_ne hkm]
    rw [hd_eq]; fin_cases m <;>
      simp [linFormOfHomog1, GapB.QIrred.LinForm.toPoly,
            GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
            GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
  · have hp0 : p.coeff d = 0 := by by_contra hne; exact hdeg (hp hne)
    have hL0 : (linFormOfHomog1 p).toPoly.coeff d = 0 := by
      by_contra hne; exact hdeg (linForm_toPoly_isHomogeneous (linFormOfHomog1 p) hne)
    rw [hp0, hL0]

/-- Width-3 impossibility transferred to `GapB` coordinates (`P6 K`). -/
theorem no_width3_TMat_P6
    (A : Matrix (Fin 4) (Fin 3) (GapB.QIrred.P6 K))
    (B : Matrix (Fin 3) (Fin 4) (GapB.QIrred.P6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hAB : A * B = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4) :
    False := by
  let φ : GapB.QIrred.P6 K →+* R6S K := (MvPolynomial.renameEquiv K s2ToS3Equiv.symm).toRingHom
  have hA' : ∀ i r, (A.map φ i r).IsHomogeneous 1 := fun i r =>
    (hA1 i r).rename_isHomogeneous
  have hB' : ∀ r j, (B.map φ r j).IsHomogeneous 1 := fun r j =>
    (hB1 r j).rename_isHomogeneous
  have hAB' : A.map φ * B.map φ = TMat_S K := by
    have h1 : A.map φ * B.map φ = (A * B).map φ := by
      apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [h1, hAB, ← TMat_S_map_s2ToS3 (K := K)]
    apply Matrix.ext; intro i j
    change MvPolynomial.rename s2ToS3Equiv.symm (MvPolynomial.rename s2ToS3Equiv (TMat_S K i j)) =
      TMat_S K i j
    rw [MvPolynomial.rename_rename]
    simp
  exact prop44_part1_no_width3_TMat_S (A.map φ) (B.map φ) hA' hB' hAB'

/-- Irreducibility and primality of `GapB.QIrred.qPoly` in `P6 K`. -/
theorem qPoly_P6_irreducible : Irreducible (GapB.QIrred.qPoly (K := K)) := by
  have hq : GapB.QIrred.qPoly (K := K) =
      MvPolynomial.rename s2ToS3Equiv (embedR4toR6S (qPoly K)) := by
    simp [GapB.QIrred.qPoly, GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y3, GapB.QIrred.Y4,
          embedR4toR6S, qPoly, s2ToS3Equiv]
  let eS : R6S K ≃ₐ[K] GapB.QIrred.P6 K := MvPolynomial.renameEquiv K s2ToS3Equiv
  suffices hR6 : Irreducible (embedR4toR6S (qPoly K)) by
    rw [hq]; exact (MulEquiv.irreducible_iff eS.toMulEquiv).mpr hR6
  let e1 := MvPolynomial.finSuccEquiv K 5
  suffices h : Irreducible (e1 (embedR4toR6S (qPoly K))) by
    exact (MulEquiv.irreducible_iff e1.toMulEquiv).mp h
  have hX0 : e1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
    finSuccEquiv_X_succ_of_eq K (by decide)
  have hX2 : e1 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) :=
    finSuccEquiv_X_succ_of_eq K (by decide)
  have hX3 : e1 (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) :=
    finSuccEquiv_X_succ_of_eq K (by decide)
  have hp : e1 (embedR4toR6S (qPoly K)) =
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 5) K) * Polynomial.X +
      Polynomial.C ((MvPolynomial.X 1 : MvPolynomial (Fin 5) K) * MvPolynomial.X 2) := by
    simp only [embedR4toR6S, qPoly, map_add, map_mul, MvPolynomial.eval₂Hom_X']
    change e1 (MvPolynomial.X 1) * e1 (MvPolynomial.X 0) +
      e1 (MvPolynomial.X 2) * e1 (MvPolynomial.X 3) = _
    rw [hX0, hX1, hX2, hX3, ← map_mul]
  rw [hp]
  set p : Polynomial (MvPolynomial (Fin 5) K) :=
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (MvPolynomial.X 1 * MvPolynomial.X 2)
  have hX0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 5) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hdeg : p.natDegree = 1 := natDegree_C_mul_X_add_C_eq_one hX0_ne _
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg.symm
  have hC_unit : ∀ c : MvPolynomial (Fin 5) K, Polynomial.C c ∣ p → IsUnit c := by
    rintro c ⟨r, hr⟩
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 5) K) = c * r.coeff 1 := by
      simpa [p, Polynomial.coeff_C_mul] using congrArg (fun f => f.coeff 1) hr
    have h0 : (MvPolynomial.X 1 : MvPolynomial (Fin 5) K) * MvPolynomial.X 2 = c * r.coeff 0 := by
      simpa [p, Polynomial.coeff_C_mul] using congrArg (fun f => f.coeff 0) hr
    rcases (prime_X_mv K (0 : Fin 5)).irreducible.isUnit_or_isUnit h1 with huc | hur1
    · exact huc
    · rcases hur1 with ⟨u, hu_eq⟩
      have hc_eq : c = MvPolynomial.X 0 * (↑u⁻¹ : MvPolynomial (Fin 5) K) := by
        calc c = c * ((↑u : MvPolynomial (Fin 5) K) * ↑u⁻¹) := by simp
          _ = (c * r.coeff 1) * ↑u⁻¹ := by rw [← mul_assoc, hu_eq]
          _ = MvPolynomial.X 0 * ↑u⁻¹ := by rw [← h1]
      rw [hc_eq] at h0
      have heval := congrArg (MvPolynomial.eval (![0, 1, 1, 0, 0] : Fin 5 → K)) h0
      simp at heval
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : p * (↑u⁻¹ : Polynomial (MvPolynomial (Fin 5) K)) = 1 := by rw [← hu]; simp
    have hne : (↑u⁻¹ : Polynomial (MvPolynomial (Fin 5) K)) ≠ 0 := Units.ne_zero _
    have := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul hp_ne hne, Polynomial.natDegree_one, hdeg] at this
    omega
  · intro a b hab
    have ha : a ≠ 0 := fun hz => by rw [hz, zero_mul] at hab; exact hp_ne hab
    have hb : b ≠ 0 := fun hz => by rw [hz, mul_zero] at hab; exact hp_ne hab
    have hdeg_ab : 1 = a.natDegree + b.natDegree := by
      have := congrArg Polynomial.natDegree hab
      rwa [hdeg, Polynomial.natDegree_mul ha hb] at this
    rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0 | hb0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      exact (hC_unit (a.coeff 0) ⟨b, by rwa [← Polynomial.eq_C_of_natDegree_eq_zero ha0]⟩).map Polynomial.C
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
      exact (hC_unit (b.coeff 0) ⟨a, by
        rw [hab, mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero hb0]⟩).map Polynomial.C

theorem qPoly_P6_prime : Prime (GapB.QIrred.qPoly (K := K)) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp qPoly_P6_irreducible

/-- Any nonzero homogeneous degree-1 polynomial in `MvPolynomial (Fin 6) K` gives a linear `AlgEquiv`
    mapping `X i₀` to `p` for some `i₀ : Fin 6`. -/
lemma exists_linear_algEquiv_X_to_homog1 (p : GapB.QIrred.P6 K)
    (hp1 : p.IsHomogeneous 1) (hp_ne : p ≠ 0) :
    ∃ (i₀ : Fin 6) (e : GapB.QIrred.P6 K ≃ₐ[K] GapB.QIrred.P6 K),
      e (MvPolynomial.X i₀) = p ∧
      (∀ (q : GapB.QIrred.P6 K) (n : ℕ), q.IsHomogeneous n → (e q).IsHomogeneous n) ∧
      (∀ (q : GapB.QIrred.P6 K) (n : ℕ), q.IsHomogeneous n → (e.symm q).IsHomogeneous n) := by
  let c : Fin 6 → K := fun j => p.coeff (Finsupp.single j 1)
  have hp_eq : p = ∑ j : Fin 6, C (c j) * X j := by
    have := (linFormOfHomog1_toPoly p hp1).symm
    simpa [linFormOfHomog1, GapB.QIrred.LinForm.toPoly,
           GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
           GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
           Fin.sum_univ_six, c] using this
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 6, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hp_ne; rw [hp_eq]; simp [hall]
  let gFun : Fin 6 → GapB.QIrred.P6 K := fun j =>
    if j = i₀ then
      C (c i₀)⁻¹ * (X i₀ - ∑ k ∈ Finset.univ.erase i₀, C (c k) * X k)
    else X j
  let fFun : Fin 6 → GapB.QIrred.P6 K := fun j => if j = i₀ then p else X j
  let f : GapB.QIrred.P6 K →ₐ[K] GapB.QIrred.P6 K := MvPolynomial.aeval fFun
  let g : GapB.QIrred.P6 K →ₐ[K] GapB.QIrred.P6 K := MvPolynomial.aeval gFun
  have hf_hom : ∀ j : Fin 6, (fFun j).IsHomogeneous 1 := fun j => by
    dsimp [fFun]; split_ifs
    · exact hp1
    · exact isHomogeneous_X K j
  have hg_hom : ∀ j : Fin 6, (gFun j).IsHomogeneous 1 := fun j => by
    dsimp [gFun]; split_ifs
    · refine (IsHomogeneous.sub (isHomogeneous_X K i₀) ?_).C_mul _
      exact IsHomogeneous.sum _ _ _ fun k _ => (isHomogeneous_X K k).C_mul _
    · exact isHomogeneous_X K j
  have hfg : f.comp g = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X]
    dsimp [gFun]
    split_ifs with hj
    · subst hj
      simp only [map_mul, map_sub, map_sum, aeval_C, MvPolynomial.algebraMap_eq, aeval_X, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      have her : ∑ x ∈ Finset.univ.erase j, C (c x) * fFun x =
          ∑ x ∈ Finset.univ.erase j, C (c x) * X x :=
        Finset.sum_congr rfl fun x hx => by simp [fFun, Finset.ne_of_mem_erase hx]
      rw [her]
      have hf0 : fFun j = C (c j) * X j + ∑ x ∈ Finset.univ.erase j, C (c x) * X x := by
        simp only [fFun, ↓reduceIte, hp_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [hf0]
      have hinv : C (c j)⁻¹ * C (c j) = (1 : GapB.QIrred.P6 K) := by
        rw [← map_mul, inv_mul_cancel₀ hi₀, map_one]
      calc C (c j)⁻¹ * (C (c j) * X j + ∑ x ∈ Finset.univ.erase j, C (c x) * X x -
              ∑ x ∈ Finset.univ.erase j, C (c x) * X x)
          = (C (c j)⁻¹ * C (c j)) * X j := by ring
        _ = X j := by rw [hinv, one_mul]
    · simp [fFun, hj]
  have hgf : g.comp f = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X]
    dsimp [fFun]
    split_ifs with hj
    · subst hj
      rw [hp_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [map_add, map_mul, map_sum, aeval_C, MvPolynomial.algebraMap_eq, aeval_X, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      have her : ∑ x ∈ Finset.univ.erase j, C (c x) * gFun x =
          ∑ x ∈ Finset.univ.erase j, C (c x) * X x :=
        Finset.sum_congr rfl fun x hx => by simp [gFun, Finset.ne_of_mem_erase hx]
      rw [her]
      simp only [gFun, ↓reduceIte]
      have hinv : C (c j) * C (c j)⁻¹ = (1 : GapB.QIrred.P6 K) := by
        rw [← map_mul, mul_inv_cancel₀ hi₀, map_one]
      calc C (c j) * (C (c j)⁻¹ * (X j - ∑ k ∈ Finset.univ.erase j, C (c k) * X k)) +
              ∑ x ∈ Finset.univ.erase j, C (c x) * X x
          = (C (c j) * C (c j)⁻¹) * (X j - ∑ k ∈ Finset.univ.erase j, C (c k) * X k) +
              ∑ x ∈ Finset.univ.erase j, C (c x) * X x := by ring
        _ = X j := by rw [hinv]; ring
    · simp [gFun, hj]
  let e : GapB.QIrred.P6 K ≃ₐ[K] GapB.QIrred.P6 K := AlgEquiv.ofAlgHom f g hfg hgf
  have haeval_hom : ∀ (φ : Fin 6 → GapB.QIrred.P6 K), (∀ j, (φ j).IsHomogeneous 1) →
      ∀ (q : GapB.QIrred.P6 K) (n : ℕ), q.IsHomogeneous n → (MvPolynomial.aeval φ q).IsHomogeneous n := by
    intro φ hφ q n hqn
    rw [q.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hdn : (d.weight 1 : ℕ) = n := hqn (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.aeval_monomial]
    have hprod : (∏ i ∈ d.support, φ i ^ d i).IsHomogeneous (∑ i ∈ d.support, d i) := by
      classical
      induction d.support using Finset.induction_on with
      | empty => simp; simpa using isHomogeneous_C (Fin 6) (1 : K)
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has]
        simpa using ((hφ a).pow (d a)).mul ih
    have hw : (∑ i ∈ d.support, d i) = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdn
    rw [hw] at hprod
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq, Finsupp.prod] using hprod.C_mul (q.coeff d)
  refine ⟨i₀, e, ?_, haeval_hom fFun hf_hom, haeval_hom gFun hg_hom⟩
  simp [e, f, fFun]

/-- Every nonzero homogeneous degree-1 polynomial in `P6 K` is prime. -/
lemma prime_of_homog1_ne_zero (p : GapB.QIrred.P6 K)
    (hp1 : p.IsHomogeneous 1) (hp_ne : p ≠ 0) :
    Prime p := by
  obtain ⟨i₀, e, he, _, _⟩ := exists_linear_algEquiv_X_to_homog1 p hp1 hp_ne
  rw [← he]
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr (prime_X_mv K i₀)

/-- If `p` and `q` are homogeneous of degree 1, `p ≠ 0`, and `p ∣ q`, then `q = C c * p` for some `c : K`. -/
lemma eq_C_mul_of_homog1_dvd_homog1 {p q : GapB.QIrred.P6 K}
    (hp1 : p.IsHomogeneous 1) (hp_ne : p ≠ 0) (hq1 : q.IsHomogeneous 1) (hdvd : p ∣ q) :
    ∃ c : K, q = C c * p := by
  obtain ⟨i₀, e, he, _, he_symm⟩ := exists_linear_algEquiv_X_to_homog1 p hp1 hp_ne
  rcases hdvd with ⟨u, hu⟩
  have hq'_hom : (e.symm q).IsHomogeneous 1 := he_symm q 1 hq1
  have hu' : e.symm q = X i₀ * e.symm u := by
    have := congrArg e.symm hu
    have hx : e.symm p = X i₀ := by rw [← he]; simp
    simpa [map_mul, hx] using this
  let c := (e.symm q).coeff (Finsupp.single i₀ 1)
  refine ⟨c, ?_⟩
  suffices h : e.symm q = C c * X i₀ by
    have := congrArg e h
    have heC : e (C c) = C c := e.commutes c
    simpa [map_mul, he, heC] using this
  have hsum : e.symm q = ∑ j : Fin 6, C ((e.symm q).coeff (Finsupp.single j 1)) * X j := by
    have := (linFormOfHomog1_toPoly (e.symm q) hq'_hom).symm
    simpa [linFormOfHomog1, GapB.QIrred.LinForm.toPoly,
           GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
           GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4, Fin.sum_univ_six] using this
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  suffices her0 : ∑ x ∈ Finset.univ.erase i₀, C ((e.symm q).coeff (Finsupp.single x 1)) * X x = 0 by
    rw [her0, add_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hc0 : (e.symm q).coeff (Finsupp.single j 1) = 0 := by
    have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : K))) hu'
    rw [hsum] at hev
    simp [Pi.single_apply, hji.symm] at hev
    exact hev
  simp [hc0]

/-- If `p * h` is homogeneous of degree 2 and `p` is nonzero homogeneous of degree 1,
    then `h` is homogeneous of degree 1. -/
lemma isHomogeneous_one_of_mul_isHomogeneous_two {p h : GapB.QIrred.P6 K}
    (hp1 : p.IsHomogeneous 1) (hp_ne : p ≠ 0) (hph2 : (p * h).IsHomogeneous 2) :
    h.IsHomogeneous 1 := by
  obtain ⟨i₀, e, he, he_fwd, he_symm⟩ := exists_linear_algEquiv_X_to_homog1 p hp1 hp_ne
  have h2 : (e.symm h * X i₀).IsHomogeneous 2 := by
    have hx : e.symm p = X i₀ := by rw [← he]; simp
    have hmul : e.symm (p * h) = e.symm h * X i₀ := by rw [map_mul, hx, mul_comm]
    rw [← hmul]
    exact he_symm (p * h) 2 hph2
  have h1 : (e.symm h).IsHomogeneous 1 := by
    intro d hd
    have hcoeff : ((e.symm h) * X i₀).coeff (d + Finsupp.single i₀ 1) = (e.symm h).coeff d :=
      MvPolynomial.coeff_mul_X d i₀ (e.symm h)
    have hw := h2 (by rw [hcoeff]; exact hd)
    have hadd : ((d + Finsupp.single i₀ 1).weight 1 : ℕ) = (d.weight 1 : ℕ) + 1 := by
      simp [map_add, Finsupp.weight_apply]
    omega
  simpa using he_fwd (e.symm h) 1 h1

/-- A homogeneous degree-1 polynomial cannot divide `qPoly^2` in `P6 K` (nor in `R4 K`). -/
lemma not_homog1_dvd_qPoly_P6_sq {ℓ : GapB.QIrred.P6 K}
    (hℓ1 : ℓ.IsHomogeneous 1) (hdvd : ℓ ∣ (GapB.QIrred.qPoly (K := K)) ^ 2) :
    False := by
  have hq2_ne : (GapB.QIrred.qPoly (K := K)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 GapB.QIrred.qPoly_ne_zero
  have hℓ_ne : ℓ ≠ 0 := fun h0 => hq2_ne (zero_dvd_iff.mp (h0 ▸ hdvd))
  have hprime := prime_of_homog1_ne_zero ℓ hℓ1 hℓ_ne
  have hdvd_q : ℓ ∣ GapB.QIrred.qPoly (K := K) := by
    rw [sq] at hdvd
    rcases hprime.dvd_or_dvd hdvd with h | h <;> exact h
  rcases hdvd_q with ⟨u, hu⟩
  have hq2 : (GapB.QIrred.qPoly (K := K)).IsHomogeneous 2 := by
    unfold GapB.QIrred.qPoly GapB.QIrred.X3 GapB.QIrred.X4 GapB.QIrred.Y3 GapB.QIrred.Y4
    exact ((isHomogeneous_X K 0).mul (isHomogeneous_X K 5)).add
      ((isHomogeneous_X K 1).mul (isHomogeneous_X K 4))
  have hu1 : u.IsHomogeneous 1 :=
    isHomogeneous_one_of_mul_isHomogeneous_two hℓ1 hℓ_ne (hu ▸ hq2)
  have hL1 := linFormOfHomog1_toPoly ℓ hℓ1
  have hL2 := linFormOfHomog1_toPoly u hu1
  have hfac : (linFormOfHomog1 ℓ).toPoly * (linFormOfHomog1 u).toPoly =
      C (1 : K) * GapB.QIrred.qPoly := by
    rw [hL1, hL2, map_one, one_mul, hu]
  exact one_ne_zero (GapB.QIrred.q_no_linear_factor (linFormOfHomog1 ℓ) (linFormOfHomog1 u) 1 hfac)

lemma not_homog1_R4_dvd_qPoly_sq {ℓ : R4 K}
    (hℓ1 : ℓ.IsHomogeneous 1) (hdvd : ℓ ∣ (qPoly K) ^ 2) :
    False := by
  let φ : R4 K →+* GapB.QIrred.P6 K :=
    (MvPolynomial.renameEquiv K s2ToS3Equiv).toRingHom.comp embedR4toR6S
  have hℓ_P6 : (φ ℓ).IsHomogeneous 1 := by
    dsimp [φ]
    have hemb : (embedR4toR6S ℓ).IsHomogeneous 1 := by
      have hsum : ℓ = ∑ i : Fin 4, C (ℓ.coeff (Finsupp.single i 1)) * X i := by
        apply MvPolynomial.ext; intro d
        by_cases hd1 : (d.weight 1 : ℕ) = 1
        · have hs : ∑ i ∈ d.support, d i = 1 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hd1
          have ⟨m, hm⟩ : d.support.Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hs
          have hsub : d.support = {m} := by
            ext k; simp only [Finset.mem_singleton]; constructor
            · intro hk; by_contra hkm
              have hpair : ({m, k} : Finset (Fin 4)) ⊆ d.support := by
                intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
              have hle := Finset.sum_le_sum_of_subset (f := fun i => d i) hpair
              have hm1 : 1 ≤ d m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
              have hk1 : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
              simp [Finset.sum_pair (Ne.symm hkm)] at hle; omega
            · rintro rfl; exact hm
          have hdm : d m = 1 := by simpa [hsub] using hs
          have hdeq : d = Finsupp.single m 1 := by
            ext k; by_cases hkm : k = m
            · subst hkm; simp [hdm]
            · rw [Finsupp.notMem_support_iff.mp (by simp [hsub, hkm]), Finsupp.single_eq_of_ne hkm]
          rw [hdeq, MvPolynomial.coeff_sum]
          fin_cases m <;>
            simp [Fin.sum_univ_four, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
                  Finsupp.single_eq_single_iff]
        · have h0 : ℓ.coeff d = 0 := by by_contra hne; exact hd1 (hℓ1 hne)
          rw [h0, MvPolynomial.coeff_sum]; symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : Finsupp.single i 1 ≠ d := fun h => hd1 (by rw [← h]; simp [Finsupp.weight_apply])
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
      rw [hsum, map_sum]
      refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      simp only [embedR4toR6S, map_mul, eval₂Hom_C, eval₂Hom_X']
      exact (isHomogeneous_X K _).C_mul _
    exact hemb.rename_isHomogeneous
  have hq_eq : φ (qPoly K) = GapB.QIrred.qPoly (K := K) := by
    simp [φ, embedR4toR6S, qPoly, s2ToS3Equiv,
          GapB.QIrred.qPoly, GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y3, GapB.QIrred.Y4]
  rcases hdvd with ⟨u, hu⟩
  have hdvd_P6 : φ ℓ ∣ (GapB.QIrred.qPoly (K := K)) ^ 2 := by
    refine ⟨φ u, ?_⟩
    have := congrArg φ hu
    simpa [map_pow, map_mul, hq_eq] using this
  exact not_homog1_dvd_qPoly_P6_sq hℓ_P6 hdvd_P6

/-! ### Invertible Basis Extension Lemmas over `K` -/

/-- Extend a nonzero vector `c : Fin n → K` (`n = m + 1`) to an invertible `n × n` matrix over `K`
    whose 0-th column (or last column) is `c`. -/
lemma extend_one_col0_fin4 {c : Fin 4 → K} (hc : c ≠ 0) :
    ∃ (G Ginv : Matrix (Fin 4) (Fin 4) K),
      G * Ginv = 1 ∧ Ginv * G = 1 ∧ (∀ i, G i 0 = c i) := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, c i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
  let P : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r j => if σ r = j then 1 else 0
  -- Notice `P *ᵥ c` has 0-th coordinate `(P *ᵥ c) 0 = c (σ 0) = c i₀ ≠ 0`
  let c' : Fin 4 → K := fun r => c (σ r)
  have hc'0 : c' 0 ≠ 0 := by simp [c', σ, hi₀]
  let E : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun r j =>
      if j = 0 then c' r
      else if r = j then 1 else 0
  let Einv : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun r j =>
      if r = 0 then (if j = 0 then (c' 0)⁻¹ else 0)
      else if j = 0 then -(c' r * (c' 0)⁻¹)
      else if r = j then 1 else 0
  have hEE : E * Einv = 1 := by
    apply Matrix.ext; intro r j
    fin_cases r <;> fin_cases j <;>
      simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_four, hc'0] <;> ring
  have hEinvE : Einv * E = 1 := by
    apply Matrix.ext; intro r j
    fin_cases r <;> fin_cases j <;>
      simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_four, hc'0] <;> ring
  have hPP : P * P = 1 := by
    apply Matrix.ext; intro r j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
    · simp [P, Matrix.one_apply, σ]
    · intro x _ hx; simp [P, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨P * E, Einv * P, ?_, ?_, ?_⟩
  · calc (P * E) * (Einv * P) = P * (E * Einv) * P := by simp [Matrix.mul_assoc]
      _ = P * P := by rw [hEE, Matrix.mul_one]
      _ = 1 := hPP
  · calc (Einv * P) * (P * E) = Einv * (P * P) * E := by simp [Matrix.mul_assoc]
      _ = Einv * E := by rw [hPP, Matrix.mul_one]
      _ = 1 := hEinvE
  · intro i
    have hPE : (P * E) i 0 = E (σ i) 0 := by
      simp [P, Matrix.mul_apply]
    rw [hPE]
    simp [E, c', σ]

/-- Extend two linearly independent vectors `p₁, p₂ : Fin 4 → K` to an invertible `4 × 4` matrix
    whose columns 0 and 1 are `p₁` and `p₂`. -/
lemma extend_two_cols01_fin4 {p₁ p₂ : Fin 4 → K}
    (hind : ∀ a₁ a₂ : K, a₁ • p₁ + a₂ • p₂ = 0 → a₁ = 0 ∧ a₂ = 0) :
    ∃ (G Ginv : Matrix (Fin 4) (Fin 4) K),
      G * Ginv = 1 ∧ Ginv * G = 1 ∧ (∀ i, G i 0 = p₁ i) ∧ (∀ i, G i 1 = p₂ i) := by
  have hp₁_ne : p₁ ≠ 0 := fun h0 => by
    have := (hind 1 0 (by simp [h0])).1; exact one_ne_zero this
  obtain ⟨G₁, G₁inv, hG₁R, hG₁L, hG₁col0⟩ := extend_one_col0_fin4 hp₁_ne
  let q : Fin 4 → K := G₁inv *ᵥ p₂
  have hq_tail : ∃ j : Fin 3, q j.succ ≠ 0 := by
    by_contra hall; push Not at hall
    have hq_eq : p₂ = (q 0) • p₁ := by
      have hp₂_eq : G₁ *ᵥ q = p₂ := by
        simp [q, Matrix.mulVec_mulVec, hG₁R]
      have h1 : q 1 = 0 := hall 0
      have h2 : q 2 = 0 := hall 1
      have h3 : q 3 = 0 := hall 2
      rw [← hp₂_eq]; funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3, hG₁col0, mul_comm]
    have := (hind (-q 0) 1 (by ext i; simp [hq_eq])).2
    exact one_ne_zero this
  rcases hq_tail with ⟨j₀, hj₀⟩
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 j₀.succ
  let Q : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r j => if τ r = j then 1 else 0
  have hτ0 : τ 0 = 0 := by
    apply Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j₀).symm
  let q' : Fin 4 → K := fun r => q (τ r)
  have hq'1 : q' 1 ≠ 0 := by simp [q', τ, hj₀]
  let E₂ : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun r j =>
      if j = 1 then q' r
      else if r = j then 1 else 0
  let E₂inv : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun r j =>
      if r = 1 then (if j = 1 then (q' 1)⁻¹ else 0)
      else if j = 1 then -(q' r * (q' 1)⁻¹)
      else if r = j then 1 else 0
  have hE₂R : E₂ * E₂inv = 1 := by
    apply Matrix.ext; intro r j
    fin_cases r <;> fin_cases j <;>
      simp [E₂, E₂inv, Matrix.mul_apply, Fin.sum_univ_four, hq'1] <;> ring
  have hE₂L : E₂inv * E₂ = 1 := by
    apply Matrix.ext; intro r j
    fin_cases r <;> fin_cases j <;>
      simp [E₂, E₂inv, Matrix.mul_apply, Fin.sum_univ_four, hq'1] <;> ring
  have hQQ : Q * Q = 1 := by
    apply Matrix.ext; intro r j
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ r)]
    · simp [Q, Matrix.one_apply, τ]
    · intro x _ hx; simp [Q, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨G₁ * Q * E₂, E₂inv * Q * G₁inv, ?_, ?_, ?_, ?_⟩
  · calc (G₁ * Q * E₂) * (E₂inv * Q * G₁inv)
        = G₁ * Q * (E₂ * E₂inv) * Q * G₁inv := by simp [Matrix.mul_assoc]
      _ = G₁ * (Q * Q) * G₁inv := by rw [hE₂R, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = G₁ * G₁inv := by rw [hQQ, Matrix.mul_one]
      _ = 1 := hG₁R
  · calc (E₂inv * Q * G₁inv) * (G₁ * Q * E₂)
        = E₂inv * Q * (G₁inv * G₁) * Q * E₂ := by simp [Matrix.mul_assoc]
      _ = E₂inv * (Q * Q) * E₂ := by rw [hG₁L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = E₂inv * E₂ := by rw [hQQ, Matrix.mul_one]
      _ = 1 := hE₂L
  · intro i
    have hE₂_0 : ∀ r, E₂ r 0 = if r = 0 then 1 else 0 := fun r => by simp [E₂]
    have hQE₂_0 : ∀ r, (Q * E₂) r 0 = if r = 0 then 1 else 0 := fun r => by
      have : (Q * E₂) r 0 = E₂ (τ r) 0 := by
        simp [Q, Matrix.mul_apply]
      rw [this, hE₂_0]
      have hiff : τ r = 0 ↔ r = 0 := ⟨fun h => by simpa [τ, hτ0] using congrArg τ h, fun h => by rw [h, hτ0]⟩
      simp [hiff]
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, hQE₂_0, hG₁col0]
  · intro i
    have hE₂_1 : ∀ r, E₂ r 1 = q' r := fun r => by simp [E₂]
    have hQE₂_1 : ∀ r, (Q * E₂) r 1 = q r := fun r => by
      have : (Q * E₂) r 1 = E₂ (τ r) 1 := by
        simp [Q, Matrix.mul_apply]
      rw [this, hE₂_1]; simp [q', τ]
    rw [Matrix.mul_assoc]
    have hmulq : (G₁ *ᵥ q) i = p₂ i := by
      have : G₁ *ᵥ q = p₂ := by simp [q, Matrix.mulVec_mulVec, hG₁R]
      exact congrFun this i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQE₂_1] using hmulq

/-! ### Cauchy-Binet for `3 × 4` by `4 × 3` and Kernel Proportionality -/

lemma cauchy_binet_3x4 {R : Type*} [CommRing R]
    (P : Matrix (Fin 3) (Fin 4) R) (Q : Matrix (Fin 4) (Fin 3) R) :
    (P * Q).det =
      ∑ k : Fin 4, (P.submatrix id k.succAbove).det * (Q.submatrix k.succAbove id).det := by
  simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_four, Matrix.submatrix_apply, Fin.succAbove]
  ring

lemma TMat_P6_minor_012_ne_zero (h2 : (2 : K) ≠ 0) :
    ((GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
        GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4).submatrix
        ![0, 1, 2] ![0, 1, 2]).det ≠ 0 := by
  have hdet :
      ((GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
          GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4).submatrix
          ![0, 1, 2] ![0, 1, 2]).det =
      C (2 : K) * GapB.QIrred.qPoly * GapB.QIrred.Y1 * GapB.QIrred.Y2 * GapB.QIrred.X4 ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, GapB.KerSpan.TMat, GapB.KerSpan.qExpr, GapB.QIrred.qPoly,
               Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
               Matrix.head_cons, Matrix.tail_cons, map_ofNat]
    ring
  rw [hdet]
  have hC2 : (C (2 : K) : GapB.QIrred.P6 K) ≠ 0 := by
    intro h0; exact h2 (by simpa using congrArg (MvPolynomial.eval 0) h0)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hC2 GapB.QIrred.qPoly_ne_zero) GapB.QIrred.Y1_ne_zero)
      GapB.QIrred.Y2_ne_zero)
    (pow_ne_zero 2 GapB.QIrred.X4_ne_zero)

/-- In width 4, `A * B = TMat_P6` has no nonzero constant right kernel vector. -/
lemma no_const_right_ker_width4_P6
    (A B : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hAB : A * B = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4)
    (c : Fin 4 → K) (hAc : A *ᵥ (fun r => C (c r)) = 0) :
    c = 0 := by
  by_contra hc
  obtain ⟨G, Ginv, hGR, _, hGcol0⟩ := extend_one_col0_fin4 hc
  let A' := A * G.map (C : K → GapB.QIrred.P6 K)
  let B' := Ginv.map (C : K → GapB.QIrred.P6 K) * B
  have hA'0 : ∀ i, A' i 0 = 0 := fun i => by
    have := congrFun hAc i
    simpa [A', Matrix.mul_apply, Matrix.mulVec, dotProduct, hGcol0] using this
  let A3 : Matrix (Fin 4) (Fin 3) (GapB.QIrred.P6 K) := fun i r => A' i r.succ
  let B3 : Matrix (Fin 3) (Fin 4) (GapB.QIrred.P6 K) := fun r j => B' r.succ j
  have hA3_1 : ∀ i r, (A3 i r).IsHomogeneous 1 := fun i r => by
    dsimp [A3, A']; rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    rw [Matrix.map_apply, mul_comm]; exact (hA1 i k).C_mul _
  have hB3_1 : ∀ r j, (B3 r j).IsHomogeneous 1 := fun r j => by
    dsimp [B3, B']; rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    rw [Matrix.map_apply]; exact (hB1 k j).C_mul _
  have hA'B' : A' * B' = A * B := by
    have hGG : G.map (C : K → GapB.QIrred.P6 K) * Ginv.map C = 1 := by
      calc G.map (C : K → GapB.QIrred.P6 K) * Ginv.map C
          = (G * Ginv).map C := by
            apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
        _ = (1 : Matrix (Fin 4) (Fin 4) K).map C := by rw [hGR]
        _ = 1 := by apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    calc A' * B' = A * (G.map C * Ginv.map C) * B := by simp [A', B', Matrix.mul_assoc]
      _ = A * B := by rw [hGG, Matrix.mul_one]
  have hA3B3 : A3 * B3 = A' * B' := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ (f := fun r => A' i r * B' r j)]
    simp [hA'0 i, A3, B3]
  exact no_width3_TMat_P6 A3 B3 hA3_1 hB3_1 (hA3B3.trans (hA'B'.trans hAB))

/-- Homogeneous scaling map on `P6 K`: `X j ↦ Polynomial.X * Polynomial.C (X j)`. -/
def scaleHomP6 : GapB.QIrred.P6 K →ₐ[K] Polynomial (GapB.QIrred.P6 K) :=
  MvPolynomial.aeval (fun j => Polynomial.X * Polynomial.C (MvPolynomial.X j))

lemma scaleHomP6_homog1 {p : GapB.QIrred.P6 K} (hp : p.IsHomogeneous 1) :
    scaleHomP6 p = Polynomial.X * Polynomial.C p := by
  have := (linFormOfHomog1_toPoly p hp).symm
  conv_lhs => rw [this]
  conv_rhs => rw [this]
  simp [scaleHomP6, GapB.QIrred.LinForm.toPoly,
        GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
        GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4]
  ring

lemma scaleHomP6_qPoly :
    scaleHomP6 (GapB.QIrred.qPoly (K := K)) =
      Polynomial.X ^ 2 * Polynomial.C (GapB.QIrred.qPoly (K := K)) := by
  simp [scaleHomP6, GapB.QIrred.qPoly, GapB.QIrred.X3, GapB.QIrred.X4,
        GapB.QIrred.Y3, GapB.QIrred.Y4]
  ring

lemma scaleHomP6_coeff_zero (p : GapB.QIrred.P6 K) :
    (scaleHomP6 p).coeff 0 = C (MvPolynomial.eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleHomP6]
  | add f g hf hg =>
      rw [map_add]
      change (scaleHomP6 f + scaleHomP6 g).coeff 0 =
        C (MvPolynomial.eval 0 (f + g))
      rw [Polynomial.coeff_add, hf, hg, MvPolynomial.eval_add]
      simp only [map_add]
  | mul_X f m hf =>
      rw [map_mul]
      have hX : scaleHomP6 (MvPolynomial.X m : GapB.QIrred.P6 K) =
          Polynomial.X * Polynomial.C (MvPolynomial.X m) := by
        simp [scaleHomP6]
      rw [hX]
      rw [show scaleHomP6 f * (Polynomial.X * Polynomial.C (MvPolynomial.X m)) =
          Polynomial.X * (Polynomial.C (MvPolynomial.X m) * scaleHomP6 f) by ring,
        Polynomial.coeff_X_mul_zero]
      simp [MvPolynomial.eval_mul, MvPolynomial.eval_X]

/-! ### Subcase A (`v = ![X3, X4, 0, 0]`) -/

set_option maxHeartbeats 1600000 in
private theorem prop44_subcase_v_X3_X4 (h2 : (2 : K) ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hAB : A * B = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4)
    (hAv : A *ᵥ ![GapB.QIrred.X3, GapB.QIrred.X4, 0, 0] = 0) :
    False := by
  have ha_col : ∀ i : Fin 4, ∃ ai : K,
      A i 0 = C ai * GapB.QIrred.X4 ∧ A i 1 = - (C ai * GapB.QIrred.X3) := fun i => by
    have hi := congrFun hAv i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hi
    have hL0 := (linFormOfHomog1_toPoly (A i 0) (hA1 i 0)).symm
    have hL1 := (linFormOfHomog1_toPoly (A i 1) (hA1 i 1)).symm
    have hneg1 := (linFormOfHomog1_toPoly (- A i 1) ((hA1 i 1).neg)).symm
    have hmul : GapB.QIrred.X3 * (linFormOfHomog1 (A i 0)).toPoly =
        GapB.QIrred.X4 * (linFormOfHomog1 (- A i 1)).toPoly := by
      rw [← hL0, ← hneg1]; linear_combination hi
    obtain ⟨c, hc0, hc1⟩ := GapB.QIrred.X3_mul_eq_X4_mul
      (linFormOfHomog1 (A i 0)) (linFormOfHomog1 (- A i 1)) hmul
    rw [← hL0] at hc0; rw [← hneg1] at hc1
    exact ⟨c, hc0, by linear_combination -hc1⟩
  choose a ha0 ha1 using ha_col
  by_cases htop0 : a 0 = 0 ∧ a 1 = 0
  · -- Columns 0 and 1 of A_top are 0: P * B''_L = U and P * B''_R = M
    let P : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) := fun i r => A ⟨i.val, by omega⟩ ⟨2 + r.val, by omega⟩
    let B2L : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) := fun r j => B ⟨2 + r.val, by omega⟩ ⟨j.val, by omega⟩
    let B2R : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) := fun r j => B ⟨2 + r.val, by omega⟩ ⟨2 + j.val, by omega⟩
    have hAtop01 : ∀ i : Fin 2, A ⟨i.val, by omega⟩ 0 = 0 ∧ A ⟨i.val, by omega⟩ 1 = 0 := fun i => by
      fin_cases i <;> simp [ha0, ha1, htop0.1, htop0.2]
    have hPB_L : P * B2L = !![0, GapB.QIrred.qPoly; GapB.QIrred.qPoly, 0] := by
      apply Matrix.ext; intro i j
      have h := congrFun (congrFun hAB ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
      rw [Matrix.mul_apply, Fin.sum_univ_four] at h
      rw [(hAtop01 i).1, (hAtop01 i).2, zero_mul, zero_mul, zero_add, zero_add] at h
      fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [P, B2L];
         simpa [GapB.KerSpan.TMat, GapB.KerSpan.qExpr, GapB.QIrred.qPoly] using h)
    have hPB_R0 : P *ᵥ (fun r => B2R r 0) = GapB.QIrred.X4 (K := K) • ![GapB.QIrred.Y2, GapB.QIrred.Y1] := by
      funext i
      have h := congrFun (congrFun hAB ⟨i.val, by omega⟩) 2
      rw [Matrix.mul_apply, Fin.sum_univ_four] at h
      rw [(hAtop01 i).1, (hAtop01 i).2, zero_mul, zero_mul, zero_add, zero_add] at h
      fin_cases i <;>
        (dsimp [P, B2R, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two];
         simpa [GapB.KerSpan.TMat, mul_comm] using h)
    have hdet_mul : P.det * B2L.det = - (GapB.QIrred.qPoly (K := K)) ^ 2 := by
      have := congrArg Matrix.det hPB_L
      rw [Matrix.det_mul] at this
      exact this.trans (by simp [Matrix.det_fin_two]; ring)
    have hdetP_ne : P.det ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hdet_mul
      exact pow_ne_zero 2 GapB.QIrred.qPoly_ne_zero (neg_eq_zero.mp hdet_mul.symm)
    have hq_dvd_P : GapB.QIrred.qPoly (K := K) ∣ P.det := by
      by_contra hnd
      have hq1 : GapB.QIrred.qPoly (K := K) ∣ P.det * B2L.det :=
        ⟨- GapB.QIrred.qPoly, by linear_combination hdet_mul⟩
      rcases (qPoly_P6_prime.dvd_or_dvd hq1).resolve_left hnd with ⟨u, hu⟩
      have hpu : GapB.QIrred.qPoly * (P.det * u + GapB.QIrred.qPoly) = 0 := by
        linear_combination hdet_mul - P.det * hu
      have hpu' : P.det * u = - GapB.QIrred.qPoly :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hpu).resolve_left GapB.QIrred.qPoly_ne_zero)
      have hq2 : GapB.QIrred.qPoly (K := K) ∣ P.det * u := ⟨-1, by linear_combination hpu'⟩
      rcases (qPoly_P6_prime.dvd_or_dvd hq2).resolve_left hnd with ⟨w, hw⟩
      have hunit : GapB.QIrred.qPoly * (P.det * w + 1) = 0 := by
        linear_combination hpu' - P.det * hw
      have h1 : P.det * w = -1 :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hunit).resolve_left GapB.QIrred.qPoly_ne_zero)
      have hev0 : MvPolynomial.eval (0 : Fin 6 → K) P.det = 0 := by
        have h00 : MvPolynomial.eval 0 (P 0 0) = 0 := by
          rw [← linFormOfHomog1_toPoly (P 0 0) (hA1 0 2)]; simp [GapB.QIrred.LinForm.toPoly, GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4]
        have h01 : MvPolynomial.eval 0 (P 0 1) = 0 := by
          rw [← linFormOfHomog1_toPoly (P 0 1) (hA1 0 3)]; simp [GapB.QIrred.LinForm.toPoly, GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4]
        rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, h00, h01]; ring
      have := congrArg (MvPolynomial.eval (0 : Fin 6 → K)) h1
      rw [map_mul, hev0, zero_mul, map_neg, map_one] at this; exact zero_ne_one (by linear_combination -this)
    let wY : Fin 2 → GapB.QIrred.P6 K := P.adjugate *ᵥ ![GapB.QIrred.Y2, GapB.QIrred.Y1]
    have hadj_eq : P.det • (fun r => B2R r 0) = GapB.QIrred.X4 (K := K) • wY := by
      calc P.det • (fun r => B2R r 0)
          = (P.adjugate * P) *ᵥ (fun r => B2R r 0) := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = P.adjugate *ᵥ (P *ᵥ (fun r => B2R r 0)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = GapB.QIrred.X4 • wY := by rw [hPB_R0, Matrix.mulVec_smul]
    have hwY_zero : ∀ i : Fin 2, wY i = 0 := fun i => by
      have hi := congrFun hadj_eq i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      have hdvd_X4w : GapB.QIrred.qPoly (K := K) ∣ GapB.QIrred.X4 * wY i :=
        dvd_trans hq_dvd_P ⟨B2R i 0, hi.symm⟩
      have hnot_X4 : ¬ (GapB.QIrred.qPoly (K := K) ∣ GapB.QIrred.X4) := by
        rintro ⟨t, ht⟩
        have := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0, 0] : Fin 6 → K)) ht
        simp [GapB.QIrred.X4, GapB.QIrred.eval_q_vec6] at this
      have hPmat : P = !![P 0 0, P 0 1; P 1 0, P 1 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have hPadj : P.adjugate = !![P 1 1, -P 0 1; -P 1 0, P 0 0] := by
        rw [hPmat, Matrix.adjugate_fin_two]
      rcases (qPoly_P6_prime.dvd_or_dvd hdvd_X4w).resolve_left hnot_X4 with ⟨c, hc⟩
      have hscale_wY : scaleHomP6 (wY i) = Polynomial.X ^ 2 * Polynomial.C (wY i) := by
        fin_cases i
        · change scaleHomP6 (wY (0 : Fin 2)) =
            Polynomial.X ^ 2 * Polynomial.C (wY (0 : Fin 2))
          have hrow : wY 0 = P 1 1 * GapB.QIrred.Y2 - P 0 1 * GapB.QIrred.Y1 := by
            simp [wY, Matrix.mulVec, dotProduct, hPadj, Fin.sum_univ_two]
            ring
          rw [hrow, map_sub, map_mul, map_mul,
            show P 1 1 = A 1 3 by rfl,
            show P 0 1 = A 0 3 by rfl,
            scaleHomP6_homog1 (hA1 1 3), scaleHomP6_homog1 (hA1 0 3)]
          have hY2 : scaleHomP6 (GapB.QIrred.Y2 (K := K)) =
              Polynomial.C (GapB.QIrred.Y2 (K := K)) * (Polynomial.X : Polynomial (GapB.QIrred.P6 K)) := by
            simp [scaleHomP6, GapB.QIrred.Y2]
          have hY1 : scaleHomP6 (GapB.QIrred.Y1 (K := K)) =
              Polynomial.C (GapB.QIrred.Y1 (K := K)) * (Polynomial.X : Polynomial (GapB.QIrred.P6 K)) := by
            simp [scaleHomP6, GapB.QIrred.Y1]
          rw [hY2, hY1]
          simp only [map_sub, map_mul]
          ring
        · change scaleHomP6 (wY (1 : Fin 2)) =
            Polynomial.X ^ 2 * Polynomial.C (wY (1 : Fin 2))
          have hrow : wY 1 = -(P 1 0 * GapB.QIrred.Y2) + P 0 0 * GapB.QIrred.Y1 := by
            simp [wY, Matrix.mulVec, dotProduct, hPadj, Fin.sum_univ_two] <;> ring
          rw [hrow, map_add, map_neg, map_mul, map_mul,
            show P 1 0 = A 1 2 by rfl,
            show P 0 0 = A 0 2 by rfl,
            scaleHomP6_homog1 (hA1 1 2), scaleHomP6_homog1 (hA1 0 2)]
          have hY2 : scaleHomP6 (GapB.QIrred.Y2 (K := K)) =
              Polynomial.C (GapB.QIrred.Y2 (K := K)) * (Polynomial.X : Polynomial (GapB.QIrred.P6 K)) := by
            simp [scaleHomP6, GapB.QIrred.Y2]
          have hY1 : scaleHomP6 (GapB.QIrred.Y1 (K := K)) =
              Polynomial.C (GapB.QIrred.Y1 (K := K)) * (Polynomial.X : Polynomial (GapB.QIrred.P6 K)) := by
            simp [scaleHomP6, GapB.QIrred.Y1]
          rw [hY2, hY1]
          simp only [map_add, map_neg, map_mul]
          ring
      have hsc := congrArg scaleHomP6 hc
      rw [hscale_wY, map_mul, scaleHomP6_qPoly] at hsc
      have hc2 := congrArg (fun f => f.coeff 2) hsc
      simp only [mul_assoc, Polynomial.coeff_X_pow_mul] at hc2
      have hC_coeff : (Polynomial.C (GapB.QIrred.qPoly (K := K)) * scaleHomP6 c).coeff 0 =
          GapB.QIrred.qPoly * (scaleHomP6 c).coeff 0 := by
        rw [Polynomial.coeff_C_mul]
      have hleft : (Polynomial.X ^ 2 * Polynomial.C (wY i)).coeff 2 = wY i := by
        simpa using (Polynomial.coeff_X_pow_mul (Polynomial.C (wY i)) 2 0)
      have hright : (Polynomial.X ^ 2 *
          (Polynomial.C GapB.QIrred.qPoly * scaleHomP6 c)).coeff 2 =
          (Polynomial.C GapB.QIrred.qPoly * scaleHomP6 c).coeff 0 := by
        simpa using (Polynomial.coeff_X_pow_mul
          (Polynomial.C (GapB.QIrred.qPoly (K := K)) * scaleHomP6 c) 2 0)
      rw [hleft, hright, hC_coeff] at hc2
      have hcoeff0_const : (scaleHomP6 c).coeff 0 = C (MvPolynomial.eval 0 c) := by
        exact scaleHomP6_coeff_zero c
      rw [hcoeff0_const] at hc2
      have hev := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 1] : Fin 6 → K)) hc2
      have hwY_ev : MvPolynomial.eval (![1, 0, 0, 0, 0, 1] : Fin 6 → K) (wY i) = 0 := by
        fin_cases i <;>
          simp [wY, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
                GapB.QIrred.Y1, GapB.QIrred.Y2]
      rw [hwY_ev, map_mul, GapB.QIrred.eval_q_vec6, MvPolynomial.eval_C] at hev
      have h0c : MvPolynomial.eval 0 c = 0 := by simpa using hev.symm
      rw [h0c, map_zero, mul_zero] at hc2
      exact hc2
    have hPwY : P *ᵥ wY = P.det • ![GapB.QIrred.Y2, GapB.QIrred.Y1] := by
      dsimp [wY]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h0Y1 : P.det * GapB.QIrred.Y1 = 0 := by
      have := congrFun hPwY 1
      rw [show P *ᵥ wY = 0 by
        have hw0 : wY = 0 := funext hwY_zero
        rw [hw0, Matrix.mulVec_zero]] at this
      simpa using this.symm
    exact hdetP_ne ((mul_eq_zero.mp h0Y1).resolve_right GapB.QIrred.Y1_ne_zero)
  · -- (a 0, a 1) ≠ (0, 0): first prove a 2 = 0 ∧ a 3 = 0 via Lemma A (3×3 determinant = 0)
    have htop_or : a 0 ≠ 0 ∨ a 1 ≠ 0 := by tauto
    let M₁ : Matrix (Fin 4) (Fin 3) (GapB.QIrred.P6 K) :=
      Matrix.of fun i r =>
        if r = 0 then C (a i) else if r = 1 then A i 2 else A i 3
    let M₂ : Matrix (Fin 3) (Fin 4) (GapB.QIrred.P6 K) :=
      Matrix.of fun r j =>
        if r = 0 then GapB.QIrred.X4 * B 0 j - GapB.QIrred.X3 * B 1 j
        else if r = 1 then B 2 j else B 3 j
    have hM12 : M₁ * M₂ = A * B := by
      apply Matrix.ext; intro i j
      simp only [M₁, M₂, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_four,
                 ha0 i, ha1 i, show ¬((1 : Fin 3) = 0) by decide,
                 show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide, ↓reduceIte]
      ring
    have ha23 : a 2 = 0 ∧ a 3 = 0 := by
      rcases htop_or with ha0_ne | ha1_ne
      · let L : Matrix (Fin 3) (Fin 4) (GapB.QIrred.P6 K) :=
          !![-C (a 1), C (a 0), 0, 0;
             -C (a 2), 0, C (a 0), 0;
             -C (a 3), 0, 0, C (a 0)]
        have hLM1_det : (L * M₁).det = 0 := by
          have hcol0 : ∀ r : Fin 3, (L * M₁) r 0 = 0 := fun r => by
            fin_cases r <;> simp [L, M₁, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
          simp [Matrix.det_fin_three, hcol0 0, hcol0 1, hcol0 2]
        have hLT_det : ((L * (A * B)).submatrix id ![0, 1, 2]).det = 0 := by
          have hsub : (L * (A * B)).submatrix id ![0, 1, 2] =
              (L * M₁) * (M₂.submatrix id ![0, 1, 2]) := by
            rw [← hM12, ← Matrix.mul_assoc]
            apply Matrix.ext; intro r j; simp [Matrix.mul_apply]
          rw [hsub, Matrix.det_mul, hLM1_det, zero_mul]
        rw [hAB] at hLT_det
        have hev1 : (2 : K) * a 0 ^ 2 * (a 2 - a 3) = 0 := by
          have h1 := congrArg (MvPolynomial.eval (![1, 1, 1, 1, 0, 1] : Fin 6 → K)) hLT_det
          have h0 := congrArg (MvPolynomial.eval (![1, 1, 1, 1, 0, 0] : Fin 6 → K)) hLT_det
          simp [L, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_four,
                GapB.KerSpan.TMat, GapB.KerSpan.qExpr,
                GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
                GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] at h1 h0
          linear_combination h1 - h0
        have hev2 : -(2 : K) * a 0 ^ 2 * (a 2 + a 3) = 0 := by
          have h1 := congrArg (MvPolynomial.eval (![1, -1, 1, 1, 0, 1] : Fin 6 → K)) hLT_det
          have h0 := congrArg (MvPolynomial.eval (![1, -1, 1, 1, 0, 0] : Fin 6 → K)) hLT_det
          simp [L, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_four,
                GapB.KerSpan.TMat, GapB.KerSpan.qExpr,
                GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
                GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] at h1 h0
          linear_combination h1 - h0
        have h2a0 : (2 : K) * a 0 ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 ha0_ne)
        have hsub0 : a 2 - a 3 = 0 := (mul_eq_zero.mp hev1).resolve_left h2a0
        have hadd0 : a 2 + a 3 = 0 :=
          (mul_eq_zero.mp (show (2 : K) * a 0 ^ 2 * (a 2 + a 3) = 0 by linear_combination -hev2)).resolve_left h2a0
        have ha2_0 : a 2 = 0 :=
          (mul_eq_zero.mp (show (2 : K) * a 2 = 0 by linear_combination hsub0 + hadd0)).resolve_left h2
        exact ⟨ha2_0, by linear_combination ha2_0 - hsub0⟩
      · let L : Matrix (Fin 3) (Fin 4) (GapB.QIrred.P6 K) :=
          !![C (a 1), -C (a 0), 0, 0;
             0, -C (a 2), C (a 1), 0;
             0, -C (a 3), 0, C (a 1)]
        have hLM1_det : (L * M₁).det = 0 := by
          have hcol0 : ∀ r : Fin 3, (L * M₁) r 0 = 0 := fun r => by
            fin_cases r <;> simp [L, M₁, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
          simp [Matrix.det_fin_three, hcol0 0, hcol0 1, hcol0 2]
        have hLT_det : ((L * (A * B)).submatrix id ![0, 1, 2]).det = 0 := by
          have hsub : (L * (A * B)).submatrix id ![0, 1, 2] =
              (L * M₁) * (M₂.submatrix id ![0, 1, 2]) := by
            rw [← hM12, ← Matrix.mul_assoc]
            apply Matrix.ext; intro r j; simp [Matrix.mul_apply]
          rw [hsub, Matrix.det_mul, hLM1_det, zero_mul]
        rw [hAB] at hLT_det
        have hev1 : -(2 : K) * a 1 ^ 2 * (a 2 - a 3) = 0 := by
          have h1 := congrArg (MvPolynomial.eval (![1, 1, 1, 1, 0, 1] : Fin 6 → K)) hLT_det
          have h0 := congrArg (MvPolynomial.eval (![1, 1, 1, 1, 0, 0] : Fin 6 → K)) hLT_det
          simp [L, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_four,
                GapB.KerSpan.TMat, GapB.KerSpan.qExpr,
                GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
                GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] at h1 h0
          linear_combination h1 - h0
        have hev2 : (2 : K) * a 1 ^ 2 * (a 2 + a 3) = 0 := by
          have h1 := congrArg (MvPolynomial.eval (![1, -1, 1, 1, 0, 1] : Fin 6 → K)) hLT_det
          have h0 := congrArg (MvPolynomial.eval (![1, -1, 1, 1, 0, 0] : Fin 6 → K)) hLT_det
          simp [L, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_four,
                GapB.KerSpan.TMat, GapB.KerSpan.qExpr,
                GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
                GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] at h1 h0
          linear_combination h1 - h0
        have h2a1 : (2 : K) * a 1 ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 ha1_ne)
        have hsub0 : a 2 - a 3 = 0 :=
          (mul_eq_zero.mp (show (2 : K) * a 1 ^ 2 * (a 2 - a 3) = 0 by linear_combination -hev1)).resolve_left h2a1
        have hadd0 : a 2 + a 3 = 0 := (mul_eq_zero.mp hev2).resolve_left h2a1
        have ha2_0 : a 2 = 0 :=
          (mul_eq_zero.mp (show (2 : K) * a 2 = 0 by linear_combination hsub0 + hadd0)).resolve_left h2
        exact ⟨ha2_0, by linear_combination ha2_0 - hsub0⟩
    -- Now A_bot has columns 0 and 1 equal to 0: let Cmat be its columns 2 and 3
    let Cmat : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
      fun i r => A ⟨2 + i.val, by omega⟩ ⟨2 + r.val, by omega⟩
    let B2L : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
      fun r j => B ⟨2 + r.val, by omega⟩ ⟨j.val, by omega⟩
    let B2R : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
      fun r j => B ⟨2 + r.val, by omega⟩ ⟨2 + j.val, by omega⟩
    have hAbot01 : ∀ i : Fin 2, A ⟨2 + i.val, by omega⟩ 0 = 0 ∧ A ⟨2 + i.val, by omega⟩ 1 = 0 :=
      fun i => by fin_cases i <;> simp [ha0, ha1, ha23.1, ha23.2]
    have hCB_L : Cmat * B2L =
        !![GapB.QIrred.Y2 * GapB.QIrred.X4, GapB.QIrred.Y1 * GapB.QIrred.X4;
           GapB.QIrred.Y2 * GapB.QIrred.X3, GapB.QIrred.Y1 * GapB.QIrred.X3] := by
      apply Matrix.ext; intro i j
      have h := congrFun (congrFun hAB ⟨2 + i.val, by omega⟩) ⟨j.val, by omega⟩
      rw [Matrix.mul_apply, Fin.sum_univ_four] at h
      rw [(hAbot01 i).1, (hAbot01 i).2, zero_mul, zero_mul, zero_add, zero_add] at h
      fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [Cmat, B2L];
         simpa [GapB.KerSpan.TMat] using h)
    have hCB_R : Cmat * B2R = 0 := by
      apply Matrix.ext; intro i j
      have h := congrFun (congrFun hAB ⟨2 + i.val, by omega⟩) ⟨2 + j.val, by omega⟩
      rw [Matrix.mul_apply, Fin.sum_univ_four] at h
      rw [(hAbot01 i).1, (hAbot01 i).2, zero_mul, zero_mul, zero_add, zero_add] at h
      fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [Cmat, B2R];
         simpa [GapB.KerSpan.TMat] using h)
    by_cases hCdet : Cmat.det ≠ 0
    · have hB2R0 : B2R = 0 := eq_zero_of_mul_eq_zero_of_det_ne_zero Cmat B2R hCdet hCB_R
      have h02 : C (a 0) * (GapB.QIrred.X4 * B 0 2 - GapB.QIrred.X3 * B 1 2) =
          GapB.QIrred.Y2 * GapB.QIrred.X4 := by
        have h := congrFun (congrFun hAB 0) 2
        have hb2 : B 2 2 = 0 := congrFun (congrFun hB2R0 0) 0
        have hb3 : B 3 2 = 0 := congrFun (congrFun hB2R0 1) 0
        rw [Matrix.mul_apply, Fin.sum_univ_four, ha0 0, ha1 0, hb2, hb3] at h
        simpa [GapB.KerSpan.TMat] using (by linear_combination h :
          C (a 0) * (GapB.QIrred.X4 * B 0 2 - GapB.QIrred.X3 * B 1 2) = (GapB.KerSpan.TMat _ _ _ _ _ _) 0 2)
      have h12 : C (a 1) * (GapB.QIrred.X4 * B 0 2 - GapB.QIrred.X3 * B 1 2) =
          GapB.QIrred.Y1 * GapB.QIrred.X4 := by
        have h := congrFun (congrFun hAB 1) 2
        have hb2 : B 2 2 = 0 := congrFun (congrFun hB2R0 0) 0
        have hb3 : B 3 2 = 0 := congrFun (congrFun hB2R0 1) 0
        rw [Matrix.mul_apply, Fin.sum_univ_four, ha0 1, ha1 1, hb2, hb3] at h
        simpa [GapB.KerSpan.TMat] using (by linear_combination h :
          C (a 1) * (GapB.QIrred.X4 * B 0 2 - GapB.QIrred.X3 * B 1 2) = (GapB.KerSpan.TMat _ _ _ _ _ _) 1 2)
      have hprop : C (a 1) * (GapB.QIrred.Y2 * GapB.QIrred.X4) =
          C (a 0) * (GapB.QIrred.Y1 * GapB.QIrred.X4) := by
        linear_combination -C (a 1) * h02 + C (a 0) * h12
      have ha0_0 : a 0 = 0 := by
        have := congrArg (MvPolynomial.eval (![0, 1, 1, 0, 0, 0] : Fin 6 → K)) hprop
        simpa [GapB.QIrred.X4, GapB.QIrred.Y1, GapB.QIrred.Y2] using this.symm
      have ha1_0 : a 1 = 0 := by
        have := congrArg (MvPolynomial.eval (![0, 1, 0, 1, 0, 0] : Fin 6 → K)) hprop
        simpa [GapB.QIrred.X4, GapB.QIrred.Y1, GapB.QIrred.Y2] using this
      exact htop0 ⟨ha0_0, ha1_0⟩
    · push Not at hCdet
      have hC_det_eq : Cmat 0 0 * Cmat 1 1 - Cmat 0 1 * Cmat 1 0 = 0 := by
        simpa [Matrix.det_fin_two] using hCdet
      have hu_col : ∀ k : Fin 2, ∃ uk : K,
          Cmat 0 k = C uk * GapB.QIrred.X4 ∧ Cmat 1 k = C uk * GapB.QIrred.X3 := fun k => by
        have h00 := congrFun (congrFun hCB_L 0) 0
        have h10 := congrFun (congrFun hCB_L 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
        have hrel : GapB.QIrred.Y2 * (GapB.QIrred.X4 * Cmat 1 k - GapB.QIrred.X3 * Cmat 0 k) = 0 := by
          fin_cases k
          · linear_combination - Cmat 1 0 * h00 + Cmat 0 0 * h10 - B2L 1 0 * hC_det_eq
          · linear_combination - Cmat 1 1 * h00 + Cmat 0 1 * h10 + B2L 0 0 * hC_det_eq
        have hXeq : GapB.QIrred.X3 * (linFormOfHomog1 (Cmat 0 k)).toPoly =
            GapB.QIrred.X4 * (linFormOfHomog1 (Cmat 1 k)).toPoly := by
          rw [linFormOfHomog1_toPoly (Cmat 0 k) (hA1 _ _),
              linFormOfHomog1_toPoly (Cmat 1 k) (hA1 _ _)]
          linear_combination - ((mul_eq_zero.mp hrel).resolve_left GapB.QIrred.Y2_ne_zero)
        obtain ⟨uk, hu0, hu1⟩ := GapB.QIrred.X3_mul_eq_X4_mul _ _ hXeq
        rw [linFormOfHomog1_toPoly (Cmat 0 k) (hA1 _ _)] at hu0
        rw [linFormOfHomog1_toPoly (Cmat 1 k) (hA1 _ _)] at hu1
        exact ⟨uk, hu0, hu1⟩
      choose u hu0 hu1 using hu_col
      have hu_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h0; push Not at h0
        have hC0 : Cmat = 0 := by
          apply Matrix.ext; intro i k; fin_cases i <;> fin_cases k <;> simp [hu0, hu1, h0.1, h0.2]
        rw [hC0, Matrix.zero_mul] at hCB_L
        have := congrArg (MvPolynomial.eval (![0, 1, 0, 1, 0, 0] : Fin 6 → K))
          (congrFun (congrFun hCB_L 0) 0)
        simp [GapB.QIrred.X4, GapB.QIrred.Y2] at this
      -- Restriction π0 : P6 K →+* P6 K setting Y1 = Y2 = 0
      let π0 : GapB.QIrred.P6 K →+* GapB.QIrred.P6 K :=
        (MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 ∨ m = 3 then (0 : GapB.QIrred.P6 K) else X m)).toRingHom
      -- From hCB_L: u 0 * B2L 0 j + u 1 * B2L 1 j = Y_{2-j}, so at Y1 = Y2 = 0:
      have hB2L_π0 : ∀ j : Fin 2,
          C (u 0) * π0 (B 2 ⟨j.val, by omega⟩) + C (u 1) * π0 (B 3 ⟨j.val, by omega⟩) = 0 :=
        fun j => by
          have hj := congrFun (congrFun hCB_L 0) j
          rw [Matrix.mul_apply, Fin.sum_univ_two] at hj
          dsimp [B2L] at hj
          rw [hu0 0, hu0 1] at hj
          have hfac : GapB.QIrred.X4 * (C (u 0) * B 2 ⟨j.val, by omega⟩ +
              C (u 1) * B 3 ⟨j.val, by omega⟩ -
              (if j = 0 then GapB.QIrred.Y2 else GapB.QIrred.Y1)) = 0 := by
            fin_cases j <;> (simp [-mul_eq_zero] at hj ⊢; linear_combination hj)
          have hlin := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left GapB.QIrred.X4_ne_zero)
          have hπ := congrArg π0 hlin
          fin_cases j <;> simpa [π0, GapB.QIrred.Y1, GapB.QIrred.Y2] using hπ
      -- Eliminate one of B 2, B 3 in (A_top * B_left)|_{Y1=Y2=0} = U
      classical
      let pCol : Fin 2 → GapB.QIrred.P6 K := fun i =>
        if u 1 ≠ 0 then C (u 1) * π0 (A ⟨i.val, by omega⟩ 2) - C (u 0) * π0 (A ⟨i.val, by omega⟩ 3)
        else C (u 0) * π0 (A ⟨i.val, by omega⟩ 3) - C (u 1) * π0 (A ⟨i.val, by omega⟩ 2)
      -- Even simpler: multiply A_top * B_left = U at π0 by C (u 1) (if u 1 ≠ 0) or C (u 0) (if u 0 ≠ 0)!
      have hπ0_hom1 : ∀ f : GapB.QIrred.P6 K, f.IsHomogeneous 1 → (π0 f).IsHomogeneous 1 := by
        intro f hf
        rw [← linFormOfHomog1_toPoly f hf]
        simp [π0, GapB.QIrred.LinForm.toPoly,
              GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
              GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
              MvPolynomial.algebraMap_eq]
        refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_ <;>
          exact (isHomogeneous_X K _).C_mul _
      rcases hu_ne with hu0_ne | hu1_ne
      · -- u 0 ≠ 0: C (u 0) * π0 (B 2 j) = - C (u 1) * π0 (B 3 j)
        let P2 : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
          !![C (a 0), C (u 0) * π0 (A 0 3) - C (u 1) * π0 (A 0 2);
             C (a 1), C (u 0) * π0 (A 1 3) - C (u 1) * π0 (A 1 2)]
        let Q2 : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
          !![C (u 0) * (GapB.QIrred.X4 * π0 (B 0 0) - GapB.QIrred.X3 * π0 (B 1 0)),
             C (u 0) * (GapB.QIrred.X4 * π0 (B 0 1) - GapB.QIrred.X3 * π0 (B 1 1));
             π0 (B 3 0), π0 (B 3 1)]
        have hPQ2 : P2 * Q2 = !![0, C (u 0) * GapB.QIrred.qPoly; C (u 0) * GapB.QIrred.qPoly, 0] := by
          apply Matrix.ext; intro i j
          have hij := congrArg (fun x => C (u 0) * π0 x)
            (congrFun (congrFun hAB ⟨i.val, by omega⟩) ⟨j.val, by omega⟩)
          have hb2 := hB2L_π0 j
          have hπX3 : π0 GapB.QIrred.X3 = GapB.QIrred.X3 := by simp [π0, GapB.QIrred.X3]
          have hπX4 : π0 GapB.QIrred.X4 = GapB.QIrred.X4 := by simp [π0, GapB.QIrred.X4]
          have hπY3 : π0 GapB.QIrred.Y3 = GapB.QIrred.Y3 := by simp [π0, GapB.QIrred.Y3]
          have hπY4 : π0 GapB.QIrred.Y4 = GapB.QIrred.Y4 := by simp [π0, GapB.QIrred.Y4]
          have hπC : ∀ c : K, π0 (C c) = C c := fun c => by simp [π0]
          fin_cases i <;> fin_cases j <;>
            (simp [-mul_eq_zero, -mul_eq_mul_left_iff, Matrix.mul_apply, Fin.sum_univ_four, ha0, ha1, hπX3, hπX4, hπY3, hπY4, hπC,
                   GapB.KerSpan.TMat, GapB.KerSpan.qExpr] at hij;
             dsimp at hb2;
             simp [P2, Q2, Matrix.mul_apply, Fin.sum_univ_two, GapB.QIrred.qPoly])
          · linear_combination hij - π0 (A 0 2) * hb2
          · linear_combination hij - π0 (A 0 2) * hb2
          · linear_combination hij - π0 (A 1 2) * hb2
          · linear_combination hij - π0 (A 1 2) * hb2
        have hdet2 := congrArg Matrix.det hPQ2
        rw [Matrix.det_mul] at hdet2
        have hdet_rhs : (!![0, C (u 0) * GapB.QIrred.qPoly; C (u 0) * GapB.QIrred.qPoly, 0] :
            Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K)).det = - C (u 0 ^ 2) * GapB.QIrred.qPoly ^ 2 := by
          simp [Matrix.det_fin_two, map_pow]; ring
        rw [hdet_rhs] at hdet2
        have hP2_hom : P2.det.IsHomogeneous 1 := by
          simp only [P2, Matrix.det_fin_two, Matrix.of_apply,
                     Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          refine IsHomogeneous.sub ?_ ?_
          · exact ((IsHomogeneous.sub ((hπ0_hom1 _ (hA1 1 3)).C_mul _)
              ((hπ0_hom1 _ (hA1 1 2)).C_mul _)).C_mul _)
          · have : (C (u 0) * π0 (A 0 3) - C (u 1) * π0 (A 0 2)) * C (a 1) =
                C (a 1) * (C (u 0) * π0 (A 0 3) - C (u 1) * π0 (A 0 2)) := mul_comm _ _
            rw [this]
            exact ((IsHomogeneous.sub ((hπ0_hom1 _ (hA1 0 3)).C_mul _)
              ((hπ0_hom1 _ (hA1 0 2)).C_mul _)).C_mul _)
        have hdvd_q2 : P2.det ∣ (GapB.QIrred.qPoly (K := K)) ^ 2 := by
          refine ⟨- C ((u 0 ^ 2)⁻¹) * Q2.det, ?_⟩
          have hinv : C (u 0 ^ 2) * C ((u 0 ^ 2)⁻¹) = (1 : GapB.QIrred.P6 K) := by
            rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hu0_ne), map_one]
          calc (GapB.QIrred.qPoly (K := K)) ^ 2
              = (C (u 0 ^ 2) * C ((u 0 ^ 2)⁻¹)) * GapB.QIrred.qPoly ^ 2 := by rw [hinv, one_mul]
            _ = (- C ((u 0 ^ 2)⁻¹)) * (- C (u 0 ^ 2) * GapB.QIrred.qPoly ^ 2) := by ring
            _ = (- C ((u 0 ^ 2)⁻¹)) * (P2.det * Q2.det) := by rw [← hdet2]
            _ = P2.det * (- C ((u 0 ^ 2)⁻¹) * Q2.det) := by ring
        exact not_homog1_dvd_qPoly_P6_sq hP2_hom hdvd_q2
      · -- u 1 ≠ 0: symmetric
        let P2 : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
          !![C (a 0), C (u 1) * π0 (A 0 2) - C (u 0) * π0 (A 0 3);
             C (a 1), C (u 1) * π0 (A 1 2) - C (u 0) * π0 (A 1 3)]
        let Q2 : Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K) :=
          !![C (u 1) * (GapB.QIrred.X4 * π0 (B 0 0) - GapB.QIrred.X3 * π0 (B 1 0)),
             C (u 1) * (GapB.QIrred.X4 * π0 (B 0 1) - GapB.QIrred.X3 * π0 (B 1 1));
             π0 (B 2 0), π0 (B 2 1)]
        have hPQ2 : P2 * Q2 = !![0, C (u 1) * GapB.QIrred.qPoly; C (u 1) * GapB.QIrred.qPoly, 0] := by
          apply Matrix.ext; intro i j
          have hij := congrArg (fun x => C (u 1) * π0 x)
            (congrFun (congrFun hAB ⟨i.val, by omega⟩) ⟨j.val, by omega⟩)
          have hb2 := hB2L_π0 j
          have hπX3 : π0 GapB.QIrred.X3 = GapB.QIrred.X3 := by simp [π0, GapB.QIrred.X3]
          have hπX4 : π0 GapB.QIrred.X4 = GapB.QIrred.X4 := by simp [π0, GapB.QIrred.X4]
          have hπY3 : π0 GapB.QIrred.Y3 = GapB.QIrred.Y3 := by simp [π0, GapB.QIrred.Y3]
          have hπY4 : π0 GapB.QIrred.Y4 = GapB.QIrred.Y4 := by simp [π0, GapB.QIrred.Y4]
          have hπC : ∀ c : K, π0 (C c) = C c := fun c => by simp [π0]
          fin_cases i <;> fin_cases j <;>
            (simp [-mul_eq_zero, -mul_eq_mul_left_iff, Matrix.mul_apply, Fin.sum_univ_four, ha0, ha1, hπX3, hπX4, hπY3, hπY4, hπC,
                   GapB.KerSpan.TMat, GapB.KerSpan.qExpr] at hij;
             dsimp at hb2;
             simp [P2, Q2, Matrix.mul_apply, Fin.sum_univ_two, GapB.QIrred.qPoly])
          · linear_combination hij - π0 (A 0 3) * hb2
          · linear_combination hij - π0 (A 0 3) * hb2
          · linear_combination hij - π0 (A 1 3) * hb2
          · linear_combination hij - π0 (A 1 3) * hb2
        have hdet2 := congrArg Matrix.det hPQ2
        rw [Matrix.det_mul] at hdet2
        have hdet_rhs : (!![0, C (u 1) * GapB.QIrred.qPoly; C (u 1) * GapB.QIrred.qPoly, 0] :
            Matrix (Fin 2) (Fin 2) (GapB.QIrred.P6 K)).det = - C (u 1 ^ 2) * GapB.QIrred.qPoly ^ 2 := by
          simp [Matrix.det_fin_two, map_pow]; ring
        rw [hdet_rhs] at hdet2
        have hP2_hom : P2.det.IsHomogeneous 1 := by
          simp only [P2, Matrix.det_fin_two, Matrix.of_apply,
                     Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          refine IsHomogeneous.sub ?_ ?_
          · exact ((IsHomogeneous.sub ((hπ0_hom1 _ (hA1 1 2)).C_mul _)
              ((hπ0_hom1 _ (hA1 1 3)).C_mul _)).C_mul _)
          · have : (C (u 1) * π0 (A 0 2) - C (u 0) * π0 (A 0 3)) * C (a 1) =
                C (a 1) * (C (u 1) * π0 (A 0 2) - C (u 0) * π0 (A 0 3)) := mul_comm _ _
            rw [this]
            exact ((IsHomogeneous.sub ((hπ0_hom1 _ (hA1 0 2)).C_mul _)
              ((hπ0_hom1 _ (hA1 0 3)).C_mul _)).C_mul _)
        have hdvd_q2 : P2.det ∣ (GapB.QIrred.qPoly (K := K)) ^ 2 := by
          refine ⟨- C ((u 1 ^ 2)⁻¹) * Q2.det, ?_⟩
          have hinv : C (u 1 ^ 2) * C ((u 1 ^ 2)⁻¹) = (1 : GapB.QIrred.P6 K) := by
            rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hu1_ne), map_one]
          calc (GapB.QIrred.qPoly (K := K)) ^ 2
              = (C (u 1 ^ 2) * C ((u 1 ^ 2)⁻¹)) * GapB.QIrred.qPoly ^ 2 := by rw [hinv, one_mul]
            _ = (- C ((u 1 ^ 2)⁻¹)) * (- C (u 1 ^ 2) * GapB.QIrred.qPoly ^ 2) := by ring
            _ = (- C ((u 1 ^ 2)⁻¹)) * (P2.det * Q2.det) := by rw [← hdet2]
            _ = P2.det * (- C ((u 1 ^ 2)⁻¹) * Q2.det) := by ring
        exact not_homog1_dvd_qPoly_P6_sq hP2_hom hdvd_q2

/-! ### Subcase B (`B' *ᵥ κ = 0`, normalized so `B'_right = e₀ (X4, X3)`) -/

set_option maxHeartbeats 1600000 in
private theorem prop44_subcase_B_kappa_zero
    (A B : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K))
    (v : Fin 4 → GapB.QIrred.P6 K)
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hv1 : ∀ r, (v r).IsHomogeneous 1)
    (hv_ne : v ≠ 0)
    (hAB : A * B = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4)
    (hAv : A *ᵥ v = 0)
    (hBκ : B *ᵥ GapB.KerSpan.kappaHomog GapB.QIrred.X3 GapB.QIrred.X4 = 0) :
    False := by
  have hc_row : ∀ r : Fin 4, ∃ cr : K,
      B r 2 = C cr * GapB.QIrred.X4 ∧ B r 3 = C cr * GapB.QIrred.X3 := fun r => by
    have hr := congrFun hBκ r
    simp [GapB.KerSpan.kappaHomog, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr
    have hL2 := (linFormOfHomog1_toPoly (B r 2) (hB1 r 2)).symm
    have hL3 := (linFormOfHomog1_toPoly (B r 3) (hB1 r 3)).symm
    have hmul : GapB.QIrred.X3 * (linFormOfHomog1 (B r 2)).toPoly =
        GapB.QIrred.X4 * (linFormOfHomog1 (B r 3)).toPoly := by
      rw [← hL2, ← hL3]; linear_combination hr
    obtain ⟨cr, hc2, hc3⟩ := GapB.QIrred.X3_mul_eq_X4_mul _ _ hmul
    rw [← hL2] at hc2; rw [← hL3] at hc3
    exact ⟨cr, hc2, hc3⟩
  choose c hc2 hc3 using hc_row
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h02 := congrFun (congrFun hAB 0) 2
    simp [Matrix.mul_apply, hc2, hc0, GapB.KerSpan.TMat] at h02
    exact h02.elim GapB.QIrred.Y2_ne_zero GapB.QIrred.X4_ne_zero
  obtain ⟨G, Ginv, hGR, hGL, hGcol0⟩ := extend_one_col0_fin4 hc_ne
  let A' : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K) := A * G.map C
  let B' : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K) := Ginv.map C * B
  let v' : Fin 4 → GapB.QIrred.P6 K := Ginv.map C *ᵥ v
  have hA'1 : ∀ i r, (A' i r).IsHomogeneous 1 := fun i r => by
    dsimp [A']; rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    rw [Matrix.map_apply, mul_comm]; exact (hA1 i k).C_mul _
  have hB'1 : ∀ r j, (B' r j).IsHomogeneous 1 := fun r j => by
    dsimp [B']; rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    rw [Matrix.map_apply]; exact (hB1 k j).C_mul _
  have hv'1 : ∀ r, (v' r).IsHomogeneous 1 := fun r => by
    dsimp [v']; rw [Matrix.mulVec, dotProduct]
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    rw [Matrix.map_apply]; exact (hv1 k).C_mul _
  have hGG_C : G.map (C : K → GapB.QIrred.P6 K) * Ginv.map C = 1 := by
    calc G.map (C : K → GapB.QIrred.P6 K) * Ginv.map C
        = (G * Ginv).map C := by
          apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
      _ = (1 : Matrix (Fin 4) (Fin 4) K).map C := by rw [hGR]
      _ = 1 := by apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hGinvG_C : Ginv.map (C : K → GapB.QIrred.P6 K) * G.map C = 1 := by
    calc Ginv.map (C : K → GapB.QIrred.P6 K) * G.map C
        = (Ginv * G).map C := by
          apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
      _ = (1 : Matrix (Fin 4) (Fin 4) K).map C := by rw [hGL]
      _ = 1 := by apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hv'_ne : v' ≠ 0 := fun h0 => hv_ne (by
    have : G.map C *ᵥ v' = v := by simp [v', Matrix.mulVec_mulVec, hGG_C]
    rw [h0, Matrix.mulVec_zero] at this; exact this.symm)
  have hA'B' : A' * B' = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
    calc A' * B' = A * (G.map C * Ginv.map C) * B := by simp [A', B', Matrix.mul_assoc]
      _ = A * B := by rw [hGG_C, Matrix.mul_one]
      _ = _ := hAB
  have hA'v' : A' *ᵥ v' = 0 := by
    calc A' *ᵥ v' = A *ᵥ ((G.map C * Ginv.map C) *ᵥ v) := by simp [A', v', Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = A *ᵥ v := by rw [hGG_C, Matrix.one_mulVec]
      _ = 0 := hAv
  have hGinv_c : ∀ r : Fin 4, (Ginv *ᵥ c) r = if r = 0 then 1 else 0 := fun r => by
    have hc_eq : c = G *ᵥ (Pi.single 0 1) := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hGcol0]
    rw [hc_eq, Matrix.mulVec_mulVec, hGL, Matrix.one_mulVec]
    simp [Pi.single_apply]
  have hB'2 : ∀ r : Fin 4, B' r 2 = if r = 0 then GapB.QIrred.X4 else 0 := fun r => by
    dsimp [B']; rw [Matrix.mul_apply]
    have : ∑ k : Fin 4, (Ginv.map (C : K → GapB.QIrred.P6 K)) r k * B k 2 =
        C ((Ginv *ᵥ c) r) * GapB.QIrred.X4 := by
      simp only [Matrix.map_apply, hc2, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [this, hGinv_c]; split_ifs <;> simp
  have hA'_col0 : A' 0 0 = GapB.QIrred.Y2 ∧ A' 1 0 = GapB.QIrred.Y1 ∧
      A' 2 0 = 0 ∧ A' 3 0 = 0 := by
    have col2 := fun i : Fin 4 => congrFun (congrFun hA'B' i) 2
    have hmul0 : ∀ i : Fin 4, (A' * B') i 2 = A' i 0 * GapB.QIrred.X4 := fun i => by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hB'2 0, hB'2 1, hB'2 2, hB'2 3]; simp
    have e0 := col2 0; rw [hmul0 0] at e0
    have e1 := col2 1; rw [hmul0 1] at e1
    have e2 := col2 2; rw [hmul0 2] at e2
    have e3 := col2 3; rw [hmul0 3] at e3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [GapB.KerSpan.TMat] at e0
      exact e0.resolve_right GapB.QIrred.X4_ne_zero
    · simp [GapB.KerSpan.TMat] at e1
      exact e1.resolve_right GapB.QIrred.X4_ne_zero
    · exact (mul_eq_zero.mp (by simpa [GapB.KerSpan.TMat] using e2)).resolve_right GapB.QIrred.X4_ne_zero
    · exact (mul_eq_zero.mp (by simpa [GapB.KerSpan.TMat] using e3)).resolve_right GapB.QIrred.X4_ne_zero
  -- Restriction π0 : P6 K →+* P6 K setting Y1 = Y2 = 0
  let π0 : GapB.QIrred.P6 K →+* GapB.QIrred.P6 K :=
    (MvPolynomial.aeval (fun m : Fin 6 =>
      if m = 2 ∨ m = 3 then (0 : GapB.QIrred.P6 K) else X m)).toRingHom
  have hπ0_hom1 : ∀ f : GapB.QIrred.P6 K, f.IsHomogeneous 1 → (π0 f).IsHomogeneous 1 := by
    intro f hf
    rw [← linFormOfHomog1_toPoly f hf]
    simp [π0, GapB.QIrred.LinForm.toPoly,
          GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
          GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
          MvPolynomial.algebraMap_eq]
    refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_ <;>
      exact (isHomogeneous_X K _).C_mul _
  have hπ0_decomp : ∀ f : GapB.QIrred.P6 K, f.IsHomogeneous 1 →
      f = π0 f + C (f.coeff (Finsupp.single 2 1)) * GapB.QIrred.Y1 +
          C (f.coeff (Finsupp.single 3 1)) * GapB.QIrred.Y2 := by
    intro f hf
    have hfL := (linFormOfHomog1_toPoly f hf).symm
    conv_lhs => rw [hfL]
    conv_rhs => rw [hfL]
    simp [π0, linFormOfHomog1, GapB.QIrred.LinForm.toPoly,
          GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
          GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
          MvPolynomial.algebraMap_eq]
    ring
  let A0_top : Matrix (Fin 2) (Fin 3) (GapB.QIrred.P6 K) :=
    fun i r => π0 (A' ⟨i.val, by omega⟩ r.succ)
  let C0_bot : Matrix (Fin 2) (Fin 3) (GapB.QIrred.P6 K) :=
    fun i r => π0 (A' ⟨2 + i.val, by omega⟩ r.succ)
  let B0_L : Matrix (Fin 3) (Fin 2) (GapB.QIrred.P6 K) :=
    fun r j => π0 (B' r.succ ⟨j.val, by omega⟩)
  have hπ0_A'col0 : ∀ i : Fin 4, π0 (A' i 0) = 0 := fun i => by
    fin_cases i <;>
      simp [hA'_col0.1, hA'_col0.2.1, hA'_col0.2.2.1, hA'_col0.2.2.2,
            π0, GapB.QIrred.Y1, GapB.QIrred.Y2]
  have hA0B0 : A0_top * B0_L = !![0, GapB.QIrred.qPoly; GapB.QIrred.qPoly, 0] := by
    apply Matrix.ext; intro i j
    have h := congrArg π0 (congrFun (congrFun hA'B' ⟨i.val, by omega⟩) ⟨j.val, by omega⟩)
    rw [Matrix.mul_apply, map_sum, Fin.sum_univ_succ] at h
    rw [map_mul, hπ0_A'col0 ⟨i.val, by omega⟩, zero_mul, zero_add] at h
    have hπq : π0 (GapB.QIrred.X3 * GapB.QIrred.Y4 + GapB.QIrred.X4 * GapB.QIrred.Y3) =
        GapB.QIrred.qPoly := by
      simp [π0, GapB.QIrred.qPoly, GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y3, GapB.QIrred.Y4]
    rw [Fin.sum_univ_three] at h
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three]; dsimp [A0_top, B0_L];
       simpa [map_mul, GapB.KerSpan.TMat, GapB.KerSpan.qExpr, hπq] using h)
  have hC0B0 : C0_bot * B0_L = 0 := by
    apply Matrix.ext; intro i j
    have h := congrArg π0 (congrFun (congrFun hA'B' ⟨2 + i.val, by omega⟩) ⟨j.val, by omega⟩)
    rw [Matrix.mul_apply, map_sum, Fin.sum_univ_succ] at h
    rw [map_mul, hπ0_A'col0 ⟨2 + i.val, by omega⟩, zero_mul, zero_add] at h
    rw [Fin.sum_univ_three] at h
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three]; dsimp [C0_bot, B0_L];
       simpa [map_mul, GapB.KerSpan.TMat, π0, GapB.QIrred.Y1, GapB.QIrred.Y2] using h)
  -- Evaluate at Y1 = 1, Y2 = 0 (ev1) and Y1 = 0, Y2 = 1 (ev2)
  let ev1 : GapB.QIrred.P6 K →+* GapB.QIrred.P6 K :=
    (MvPolynomial.aeval (fun m : Fin 6 =>
      if m = 2 then (1 : GapB.QIrred.P6 K) else if m = 3 then 0 else X m)).toRingHom
  let ev2 : GapB.QIrred.P6 K →+* GapB.QIrred.P6 K :=
    (MvPolynomial.aeval (fun m : Fin 6 =>
      if m = 2 then (0 : GapB.QIrred.P6 K) else if m = 3 then 1 else X m)).toRingHom
  have hev1_π0 : ∀ f : GapB.QIrred.P6 K, ev1 (π0 f) = π0 f := by
    have hcomp :
        (MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 then (1 : GapB.QIrred.P6 K) else if m = 3 then 0 else X m)).comp
        (MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 ∨ m = 3 then (0 : GapB.QIrred.P6 K) else X m)) =
        MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 ∨ m = 3 then (0 : GapB.QIrred.P6 K) else X m) := by
      apply MvPolynomial.algHom_ext; intro m; fin_cases m <;> simp
    intro f; exact AlgHom.congr_fun hcomp f
  have hev2_π0 : ∀ f : GapB.QIrred.P6 K, ev2 (π0 f) = π0 f := by
    have hcomp :
        (MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 then (0 : GapB.QIrred.P6 K) else if m = 3 then 1 else X m)).comp
        (MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 ∨ m = 3 then (0 : GapB.QIrred.P6 K) else X m)) =
        MvPolynomial.aeval (fun m : Fin 6 =>
          if m = 2 ∨ m = 3 then (0 : GapB.QIrred.P6 K) else X m) := by
      apply MvPolynomial.algHom_ext; intro m; fin_cases m <;> simp
    intro f; exact AlgHom.congr_fun hcomp f
  have heval0_hom1 : ∀ f : GapB.QIrred.P6 K, f.IsHomogeneous 1 → MvPolynomial.eval 0 f = 0 := by
    intro f hf
    rw [← linFormOfHomog1_toPoly f hf]; simp [GapB.QIrred.LinForm.toPoly, GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4]
  by_cases hC0 : C0_bot = 0
  · -- Subcase (2,1)-a: C0_bot = 0
    let C1 : Matrix (Fin 2) (Fin 3) K :=
      fun i r => (A' ⟨2 + i.val, by omega⟩ r.succ).coeff (Finsupp.single 2 1)
    have hC_split : ∀ (i : Fin 2) (r : Fin 3),
        A' ⟨2 + i.val, by omega⟩ r.succ =
          C (C1 i r) * GapB.QIrred.Y1 +
          C ((A' ⟨2 + i.val, by omega⟩ r.succ).coeff (Finsupp.single 3 1)) * GapB.QIrred.Y2 := by
      intro i r
      have hs := hπ0_decomp (A' ⟨2 + i.val, by omega⟩ r.succ) (hA'1 _ _)
      have h0 : π0 (A' ⟨2 + i.val, by omega⟩ r.succ) = 0 := congrFun (congrFun hC0 i) r
      simpa [C1, h0] using hs
    have hC1B0 : C1.map (C : K → GapB.QIrred.P6 K) * B0_L =
        !![0, GapB.QIrred.X4; 0, GapB.QIrred.X3] := by
      apply Matrix.ext; intro i j
      have h := congrArg ev1 (congrFun (congrFun hA'B' ⟨2 + i.val, by omega⟩) ⟨j.val, by omega⟩)
      have hA0_bot : A' ⟨2 + i.val, by omega⟩ 0 = 0 := by
        fin_cases i <;> [exact hA'_col0.2.2.1; exact hA'_col0.2.2.2]
      have hexp : ev1 ((A' * B') ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩) =
          (∑ r : Fin 3, C (C1 i r) * B0_L r j) +
          C (∑ r : Fin 3, C1 i r * (B' r.succ ⟨j.val, by omega⟩).coeff (Finsupp.single 2 1)) := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hA0_bot, zero_mul, zero_add,
            map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => rw [hC_split i r, hπ0_decomp (B' r.succ ⟨j.val, by omega⟩) (hB'1 _ _)]
        simp only [map_mul, map_add, hev1_π0]
        simp [ev1, B0_L, GapB.QIrred.Y1, GapB.QIrred.Y2, MvPolynomial.algebraMap_eq, map_mul]
        ring
      rw [hexp] at h
      have hhom_sum : (∑ r : Fin 3, C (C1 i r) * B0_L r j).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun r _ => (hπ0_hom1 _ (hB'1 _ _)).C_mul _
      have hc0 : (∑ r : Fin 3, C1 i r * (B' r.succ ⟨j.val, by omega⟩).coeff (Finsupp.single 2 1)) = 0 := by
        have h0 := congrArg (MvPolynomial.eval (0 : Fin 6 → K)) h
        rw [map_add, heval0_hom1 _ hhom_sum, MvPolynomial.eval_C, zero_add] at h0
        have hT0 : MvPolynomial.eval (0 : Fin 6 → K)
            (ev1 ((GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
              GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4)
              ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩)) = 0 := by
          fin_cases i <;> fin_cases j <;>
            simp [ev1, GapB.KerSpan.TMat, GapB.QIrred.X3, GapB.QIrred.X4,
                  GapB.QIrred.Y1, GapB.QIrred.Y2]
        rw [hT0] at h0; exact h0
      rw [hc0, map_zero, add_zero] at h
      rw [Matrix.mul_apply]
      simpa [Matrix.map_apply] using h.trans (by
        fin_cases i <;> fin_cases j <;>
          simp [ev1, GapB.KerSpan.TMat, GapB.QIrred.X3, GapB.QIrred.X4,
                GapB.QIrred.Y1, GapB.QIrred.Y2])
    -- Cross product u1 of the two rows of C1 spans ker(C1)
    let u1 : Fin 3 → K :=
      ![C1 0 1 * C1 1 2 - C1 0 2 * C1 1 1,
        C1 0 2 * C1 1 0 - C1 0 0 * C1 1 2,
        C1 0 0 * C1 1 1 - C1 0 1 * C1 1 0]
    have hu1_ne : u1 ≠ 0 := by
      intro hu0
      have hm0 : u1 0 = 0 := congrFun hu0 0
      have hm1 : u1 1 = 0 := congrFun hu0 1
      have hm2 : u1 2 = 0 := congrFun hu0 2
      change C1 0 1 * C1 1 2 - C1 0 2 * C1 1 1 = 0 at hm0; change C1 0 2 * C1 1 0 - C1 0 0 * C1 1 2 = 0 at hm1; change C1 0 0 * C1 1 1 - C1 0 1 * C1 1 0 = 0 at hm2
      -- If all 2×2 minors of C1 vanish, C1.map C * B0_L has determinant 0, wait: col 1 of C1 * B0_L is (X4, X3)!
      have hc01 := congrFun (congrFun hC1B0 0) 1
      have hc11 := congrFun (congrFun hC1B0 1) 1
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
                 Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc01 hc11
      -- For every r : Fin 3, C1 0 r * X3 - C1 1 r * X4 = ...
      have hrel : ∀ r : Fin 3, C (C1 1 r) * GapB.QIrred.X4 - C (C1 0 r) * GapB.QIrred.X3 = 0 := by
        intro r
        have h1 : C (C1 1 r) * (C (C1 0 0) * B0_L 0 1 + C (C1 0 1) * B0_L 1 1 + C (C1 0 2) * B0_L 2 1) -
            C (C1 0 r) * (C (C1 1 0) * B0_L 0 1 + C (C1 1 1) * B0_L 1 1 + C (C1 1 2) * B0_L 2 1) = 0 := by
          fin_cases r
          · have h2' := congrArg (C : K → GapB.QIrred.P6 K) hm2
            have h1' := congrArg (C : K → GapB.QIrred.P6 K) hm1
            simp only [map_sub, map_mul, map_zero] at h2' h1'; dsimp
            linear_combination - B0_L 1 1 * h2' + B0_L 2 1 * h1'
          · have h2' := congrArg (C : K → GapB.QIrred.P6 K) hm2
            have h0' := congrArg (C : K → GapB.QIrred.P6 K) hm0
            simp only [map_sub, map_mul, map_zero] at h2' h0'; dsimp
            linear_combination B0_L 0 1 * h2' - B0_L 2 1 * h0'
          · have h1' := congrArg (C : K → GapB.QIrred.P6 K) hm1
            have h0' := congrArg (C : K → GapB.QIrred.P6 K) hm0
            simp only [map_sub, map_mul, map_zero] at h1' h0'; dsimp
            linear_combination - B0_L 0 1 * h1' + B0_L 1 1 * h0'
        rw [hc01, hc11] at h1; exact h1
      have hC1_zero : ∀ i r, C1 i r = 0 := fun i r => by
        have hr := hrel r
        fin_cases i
        · have := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → K)) hr
          simpa [GapB.QIrred.X3, GapB.QIrred.X4] using this
        · have := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0, 0] : Fin 6 → K)) hr
          simpa [GapB.QIrred.X3, GapB.QIrred.X4] using this
      have hc01' : (0 : GapB.QIrred.P6 K) = GapB.QIrred.X4 := by
        simpa [hC1_zero] using hc01
      exact GapB.QIrred.X4_ne_zero hc01'.symm
    -- Now col 0 of B0_L satisfies C1 * b0 = 0, so (u1 k) * (b0 m) = (u1 m) * (b0 k) for all k, m!
    have hb0_ker : ∀ i : Fin 2, ∑ r : Fin 3, C (C1 i r) * B0_L r 0 = 0 := fun i => by
      have := congrFun (congrFun hC1B0 i) 0
      fin_cases i <;> simpa [Matrix.mul_apply] using this
    have hb0_cross : ∀ r s : Fin 3, C (u1 r) * B0_L s 0 = C (u1 s) * B0_L r 0 := by
      have e0 := hb0_ker 0; rw [Fin.sum_univ_three] at e0
      have e1 := hb0_ker 1; rw [Fin.sum_univ_three] at e1
      have hu1_0 : u1 0 = C1 0 1 * C1 1 2 - C1 0 2 * C1 1 1 := rfl
      have hu1_1 : u1 1 = C1 0 2 * C1 1 0 - C1 0 0 * C1 1 2 := rfl
      have hu1_2 : u1 2 = C1 0 0 * C1 1 1 - C1 0 1 * C1 1 0 := rfl
      intro r s
      fin_cases r <;> fin_cases s <;>
        (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hu1_0, hu1_1, hu1_2, map_sub, map_mul] at e0 e1 ⊢)
      · linear_combination C (C1 1 2) * e0 - C (C1 0 2) * e1
      · linear_combination C (C1 0 1) * e1 - C (C1 1 1) * e0
      · linear_combination C (C1 0 2) * e1 - C (C1 1 2) * e0
      · linear_combination C (C1 1 0) * e0 - C (C1 0 0) * e1
      · linear_combination C (C1 1 1) * e0 - C (C1 0 1) * e1
      · linear_combination C (C1 0 0) * e1 - C (C1 1 0) * e0
    have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, u1 k₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu1_ne (funext h)
    let ℓ1 : GapB.QIrred.P6 K := C (u1 k₀)⁻¹ * B0_L k₀ 0
    have hℓ1_hom : ℓ1.IsHomogeneous 1 := (hπ0_hom1 _ (hB'1 _ _)).C_mul _
    have hb0_prop : ∀ r : Fin 3, B0_L r 0 = C (u1 r) * ℓ1 := fun r => by
      dsimp [ℓ1]
      have hcr := hb0_cross k₀ r
      have hinv : C (u1 k₀)⁻¹ * C (u1 k₀) = (1 : GapB.QIrred.P6 K) := by
        rw [← map_mul, inv_mul_cancel₀ hk₀, map_one]
      calc B0_L r 0 = (C (u1 k₀)⁻¹ * C (u1 k₀)) * B0_L r 0 := by rw [hinv, one_mul]
        _ = C (u1 k₀)⁻¹ * (C (u1 k₀) * B0_L r 0) := by ring
        _ = C (u1 k₀)⁻¹ * (C (u1 r) * B0_L k₀ 0) := by rw [hcr]
        _ = C (u1 r) * (C (u1 k₀)⁻¹ * B0_L k₀ 0) := by ring
    have hU10 : ∑ r : Fin 3, A0_top 1 r * (C (u1 r) * ℓ1) = GapB.QIrred.qPoly := by
      have h := congrFun (congrFun hA0B0 1) 0
      simpa only [Matrix.mul_apply, hb0_prop, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
    have hdvd_q : ℓ1 ∣ GapB.QIrred.qPoly (K := K) :=
      ⟨∑ r : Fin 3, A0_top 1 r * C (u1 r), by
        symm
        calc
          ℓ1 * (∑ r : Fin 3, A0_top 1 r * C (u1 r)) =
              ∑ r : Fin 3, A0_top 1 r * (C (u1 r) * ℓ1) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r hr
                ring
          _ = GapB.QIrred.qPoly := hU10⟩
    exact not_homog1_dvd_qPoly_P6_sq hℓ1_hom (dvd_trans hdvd_q ⟨GapB.QIrred.qPoly, sq _⟩)
  · -- Subcase (2,1)-b: C0_bot ≠ 0
    have ⟨i₀, k₀, hik₀⟩ : ∃ (i₀ : Fin 2) (k₀ : Fin 3), C0_bot i₀ k₀ ≠ 0 := by
      by_contra hnot
      have hzero : C0_bot = 0 := by
        apply Matrix.ext
        intro i k
        by_contra hne
        exact hnot ⟨i, k, hne⟩
      exact hC0 hzero
    let M₃ : Matrix (Fin 3) (Fin 3) (GapB.QIrred.P6 K) :=
      Matrix.of fun r s =>
        if r = 0 then A0_top 0 s else if r = 1 then A0_top 1 s else C0_bot i₀ s
    let B_ext : Matrix (Fin 3) (Fin 3) (GapB.QIrred.P6 K) :=
      Matrix.of fun s j =>
        if j = 0 then B0_L s 0 else if j = 1 then B0_L s 1 else (if s = k₀ then 1 else 0)
    have hM3_Bext : M₃ * B_ext =
        !![0, GapB.QIrred.qPoly, A0_top 0 k₀;
           GapB.QIrred.qPoly, 0, A0_top 1 k₀;
           0, 0, C0_bot i₀ k₀] := by
      apply Matrix.ext; intro r j
      have hA00 := congrFun (congrFun hA0B0 0) 0
      have hA01 := congrFun (congrFun hA0B0 0) 1
      have hA10 := congrFun (congrFun hA0B0 1) 0
      have hA11 := congrFun (congrFun hA0B0 1) 1
      have hC0' := congrFun (congrFun hC0B0 i₀) 0
      have hC1' := congrFun (congrFun hC0B0 i₀) 1
      fin_cases r
      · fin_cases j
        · simpa [M₃, B_ext, Matrix.mul_apply] using hA00
        · simpa [M₃, B_ext, Matrix.mul_apply] using hA01
        · simp [M₃, B_ext, Matrix.mul_apply, Fin.sum_univ_three]
      · fin_cases j
        · simpa [M₃, B_ext, Matrix.mul_apply] using hA10
        · simpa [M₃, B_ext, Matrix.mul_apply] using hA11
        · simp [M₃, B_ext, Matrix.mul_apply, Fin.sum_univ_three]
      · fin_cases j
        · simpa [M₃, B_ext, Matrix.mul_apply] using hC0'
        · simpa [M₃, B_ext, Matrix.mul_apply] using hC1'
        · simp [M₃, B_ext, Matrix.mul_apply, Fin.sum_univ_three]
    have hM3_det_ne : M₃.det ≠ 0 := by
      intro h0
      have hdet := congrArg Matrix.det hM3_Bext
      rw [Matrix.det_mul, h0, zero_mul] at hdet
      have hrhs : (!![0, GapB.QIrred.qPoly, A0_top 0 k₀;
                      GapB.QIrred.qPoly, 0, A0_top 1 k₀;
                      0, 0, C0_bot i₀ k₀] : Matrix (Fin 3) (Fin 3) (GapB.QIrred.P6 K)).det =
          - (GapB.QIrred.qPoly ^ 2 * C0_bot i₀ k₀) := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
      rw [hrhs] at hdet
      exact mul_ne_zero (pow_ne_zero 2 GapB.QIrred.qPoly_ne_zero) hik₀ (neg_eq_zero.mp hdet.symm)
    -- At Y1 = Y2 = 0, A' *ᵥ v' = 0 gives M₃ *ᵥ (π0 ∘ v'_{1..3}) = 0, so π0 (v' r.succ) = 0!
    let v'0_tail : Fin 3 → GapB.QIrred.P6 K := fun r => π0 (v' r.succ)
    have hM3_v0 : M₃ *ᵥ v'0_tail = 0 := by
      funext r
      fin_cases r
      · have h := congrArg π0 (congrFun hA'v' 0)
        rw [Matrix.mulVec, dotProduct, map_sum, Fin.sum_univ_succ] at h
        rw [map_mul, hπ0_A'col0 0, zero_mul, zero_add] at h
        simpa [M₃, A0_top, v'0_tail, Matrix.mulVec, dotProduct, map_mul] using h
      · have h := congrArg π0 (congrFun hA'v' 1)
        rw [Matrix.mulVec, dotProduct, map_sum, Fin.sum_univ_succ] at h
        rw [map_mul, hπ0_A'col0 1, zero_mul, zero_add] at h
        simpa [M₃, A0_top, v'0_tail, Matrix.mulVec, dotProduct, map_mul] using h
      · have h := congrArg π0 (congrFun hA'v' ⟨2 + i₀.val, by omega⟩)
        rw [Matrix.mulVec, dotProduct, map_sum, Fin.sum_univ_succ] at h
        rw [map_mul, hπ0_A'col0 ⟨2 + i₀.val, by omega⟩, zero_mul, zero_add] at h
        simpa [M₃, C0_bot, v'0_tail, Matrix.mulVec, dotProduct, map_mul] using h
    have hv'0_zero : ∀ r : Fin 3, π0 (v' r.succ) = 0 := fun r => by
      have hmat : M₃ * Matrix.of (fun (i : Fin 3) (_ : Fin 1) => v'0_tail i) = 0 := by
        apply Matrix.ext; intro i j; fin_cases j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hM3_v0 i
      have h0 := eq_zero_of_mul_eq_zero_of_det_ne_zero M₃ _ hM3_det_ne hmat
      simpa using congrFun (congrFun h0 r) 0
    -- Write v' r.succ = C (w1 r) * Y1 + C (w2 r) * Y2
    let w1 : Fin 3 → K := fun r => (v' r.succ).coeff (Finsupp.single 2 1)
    let w2 : Fin 3 → K := fun r => (v' r.succ).coeff (Finsupp.single 3 1)
    have hv'_tail_split : ∀ r : Fin 3,
        v' r.succ = C (w1 r) * GapB.QIrred.Y1 + C (w2 r) * GapB.QIrred.Y2 := fun r => by
      have hs := hπ0_decomp (v' r.succ) (hv'1 r.succ)
      rw [hv'0_zero r, zero_add] at hs; exact hs
    let v00 : GapB.QIrred.P6 K := π0 (v' 0)
    -- Apply ev1 (Y1 = 1, Y2 = 0) to A' *ᵥ v' = 0 to extract M₃ *ᵥ (C ∘ w1) = ![0, -v00, 0]
    have hM3_w1 : M₃ *ᵥ (fun r => C (w1 r)) = ![0, -v00, 0] := by
      have row_ev1 : ∀ (idx : Fin 4),
          (if idx = 1 then v00 else 0) + ∑ r : Fin 3, π0 (A' idx r.succ) * C (w1 r) = 0 := by
        intro idx
        have h := congrArg ev1 (congrFun hA'v' idx)
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply, map_add, map_mul, map_sum, map_zero] at h
        have hev1_C : ∀ c : K, ev1 (C c) = C c := fun c => by
          simp [ev1, MvPolynomial.algebraMap_eq]
        have hev1_Y1 : ev1 GapB.QIrred.Y1 = 1 := by
          simp [ev1, GapB.QIrred.Y1]
        have hev1_Y2 : ev1 GapB.QIrred.Y2 = 0 := by
          simp [ev1, GapB.QIrred.Y2]
        have hcol0_ev1 : ev1 (A' idx 0 * v' 0) =
            (if idx = 1 then v00 else 0) +
            C (if idx = 1 then (v' 0).coeff (Finsupp.single 2 1) else 0) := by
          conv_lhs => rw [map_mul, hπ0_decomp (v' 0) (hv'1 0)]
          fin_cases idx <;>
            simp [hA'_col0.1, hA'_col0.2.1, hA'_col0.2.2.1, hA'_col0.2.2.2,
                  hev1_π0, hev1_C, hev1_Y1, hev1_Y2, v00]
        have hsum_ev1 : ∑ r : Fin 3, ev1 (A' idx r.succ * v' r.succ) =
            (∑ r : Fin 3, π0 (A' idx r.succ) * C (w1 r)) +
            C (∑ r : Fin 3, (A' idx r.succ).coeff (Finsupp.single 2 1) * w1 r) := by
          rw [map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => rw [map_mul, hπ0_decomp (A' idx r.succ) (hA'1 _ _), hv'_tail_split r]
          simp only [map_add, map_mul, hev1_π0, hev1_C, hev1_Y1, hev1_Y2]
          ring
        rw [map_mul] at hcol0_ev1
        rw [hcol0_ev1, hsum_ev1] at h
        have hcomb : ((if idx = 1 then v00 else 0) + ∑ r : Fin 3, π0 (A' idx r.succ) * C (w1 r)) +
            C ((if idx = 1 then (v' 0).coeff (Finsupp.single 2 1) else 0) +
               ∑ r : Fin 3, (A' idx r.succ).coeff (Finsupp.single 2 1) * w1 r) = 0 := by
          rw [map_add]; linear_combination h
        have hhom_L : ((if idx = 1 then v00 else 0) + ∑ r : Fin 3, π0 (A' idx r.succ) * C (w1 r)).IsHomogeneous 1 := by
          refine IsHomogeneous.add ?_ (IsHomogeneous.sum _ _ _ fun r _ => ?_)
          · split_ifs
            · exact hπ0_hom1 _ (hv'1 0)
            · exact isHomogeneous_zero _ _ _
          · rw [mul_comm]; exact (hπ0_hom1 _ (hA'1 _ _)).C_mul _
        have hc_zero := congrArg (MvPolynomial.eval (0 : Fin 6 → K)) hcomb
        rw [map_add, heval0_hom1 _ hhom_L, MvPolynomial.eval_C, zero_add, map_zero] at hc_zero
        rw [hc_zero, map_zero, add_zero] at hcomb
        exact hcomb
      funext r; fin_cases r
      · simpa [M₃, A0_top, Matrix.mulVec, dotProduct] using row_ev1 0
      · have h1 := row_ev1 1
        dsimp [M₃, A0_top, Matrix.mulVec, dotProduct]
        linear_combination (by simpa using h1 : v00 + ∑ x : Fin 3, π0 (A' 1 x.succ) * C (w1 x) = 0)
      · have h2' := row_ev1 ⟨2 + i₀.val, by omega⟩
        have hne : (⟨2 + i₀.val, by omega⟩ : Fin 4) ≠ 1 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        simpa [M₃, C0_bot, Matrix.mulVec, dotProduct, hne] using h2'
    -- Compare M₃ *ᵥ (C ∘ w1) = ![0, -v00, 0] with M₃ *ᵥ (col₀ B0_L) = ![0, qPoly, 0]
    have hM3_b0 : M₃ *ᵥ (fun r => B0_L r 0) = ![0, GapB.QIrred.qPoly, 0] := by
      funext r
      have := congrFun (congrFun hM3_Bext r) 0
      fin_cases r <;> simpa [B_ext, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    have hM3_comb : M₃ *ᵥ ((GapB.QIrred.qPoly (K := K)) • (fun r => C (w1 r)) + v00 • (fun r => B0_L r 0)) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hM3_w1, hM3_b0]
      funext r; fin_cases r <;> simp <;> ring
    have hcomb0 : (GapB.QIrred.qPoly (K := K)) • (fun r => C (w1 r)) + v00 • (fun r => B0_L r 0) = 0 := by
      let v_comb : Fin 3 → GapB.QIrred.P6 K :=
        (GapB.QIrred.qPoly (K := K)) • (fun r => C (w1 r)) + v00 • (fun r => B0_L r 0)
      have hmat : M₃ * Matrix.of (fun (i : Fin 3) (_ : Fin 1) => v_comb i) = 0 := by
        apply Matrix.ext; intro i j; fin_cases j
        simpa [v_comb, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hM3_comb i
      have h0 := eq_zero_of_mul_eq_zero_of_det_ne_zero M₃ _ hM3_det_ne hmat
      funext r; simpa [v_comb] using congrFun (congrFun h0 r) 0
    have hw1_zero : ∀ r : Fin 3, w1 r = 0 := fun r => by
      have hr := congrFun hcomb0 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      have hfac : (linFormOfHomog1 v00).toPoly * (linFormOfHomog1 (B0_L r 0)).toPoly =
          C (- w1 r) * GapB.QIrred.qPoly := by
        rw [linFormOfHomog1_toPoly v00 (hπ0_hom1 _ (hv'1 0)),
            linFormOfHomog1_toPoly (B0_L r 0) (hπ0_hom1 _ (hB'1 _ _)), map_neg]
        linear_combination hr
      exact neg_eq_zero.mp (GapB.QIrred.q_no_linear_factor _ _ (- w1 r) hfac)
    have hv00_zero : v00 = 0 := by
      have hb0_ne : ∃ r : Fin 3, B0_L r 0 ≠ 0 := by
        by_contra hall; push Not at hall
        have := congrFun hM3_b0 1
        simp [Matrix.mulVec, dotProduct, hall] at this
        exact GapB.QIrred.qPoly_ne_zero this.symm
      rcases hb0_ne with ⟨r₀, hr₀⟩
      have hr := congrFun hcomb0 r₀
      simp [hw1_zero r₀] at hr
      exact hr.resolve_right hr₀
    -- Now apply ev2 (Y1 = 0, Y2 = 1) with v00 = 0 to get M₃ *ᵥ (C ∘ w2) = 0
    have hM3_w2 : M₃ *ᵥ (fun r => C (w2 r)) = 0 := by
      have row_ev2 : ∀ (idx : Fin 4), ∑ r : Fin 3, π0 (A' idx r.succ) * C (w2 r) = 0 := by
        intro idx
        have h := congrArg ev2 (congrFun hA'v' idx)
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply, map_add, map_mul, map_sum, map_zero] at h
        have hev2_C : ∀ c : K, ev2 (C c) = C c := fun c => by
          simp [ev2, MvPolynomial.algebraMap_eq]
        have hev2_Y1 : ev2 GapB.QIrred.Y1 = 0 := by
          simp [ev2, GapB.QIrred.Y1]
        have hev2_Y2 : ev2 GapB.QIrred.Y2 = 1 := by
          simp [ev2, GapB.QIrred.Y2]
        have hcol0_ev2 : ev2 (A' idx 0) * ev2 (v' 0) =
            C (if idx = 0 then (v' 0).coeff (Finsupp.single 3 1) else 0) := by
          conv_lhs => rw [hπ0_decomp (v' 0) (hv'1 0)]
          have hv00' : π0 (v' 0) = 0 := hv00_zero
          fin_cases idx <;>
            simp [hA'_col0.1, hA'_col0.2.1, hA'_col0.2.2.1, hA'_col0.2.2.2,
                  hev2_π0, hev2_C, hev2_Y1, hev2_Y2, hv00']
        have hsum_ev2 : ∑ r : Fin 3, ev2 (A' idx r.succ * v' r.succ) =
            (∑ r : Fin 3, π0 (A' idx r.succ) * C (w2 r)) +
            C (∑ r : Fin 3, (A' idx r.succ).coeff (Finsupp.single 3 1) * w2 r) := by
          rw [map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => rw [map_mul, hπ0_decomp (A' idx r.succ) (hA'1 _ _), hv'_tail_split r]
          simp only [map_add, map_mul, hev2_π0, hev2_C, hev2_Y1, hev2_Y2]
          ring
        rw [hcol0_ev2, hsum_ev2] at h
        have hcomb : (∑ r : Fin 3, π0 (A' idx r.succ) * C (w2 r)) +
            C ((if idx = 0 then (v' 0).coeff (Finsupp.single 3 1) else 0) +
               ∑ r : Fin 3, (A' idx r.succ).coeff (Finsupp.single 3 1) * w2 r) = 0 := by
          rw [map_add]; linear_combination h
        have hhom_L : (∑ r : Fin 3, π0 (A' idx r.succ) * C (w2 r)).IsHomogeneous 1 :=
          IsHomogeneous.sum _ _ _ fun r _ => by rw [mul_comm]; exact (hπ0_hom1 _ (hA'1 _ _)).C_mul _
        have hc_zero := congrArg (MvPolynomial.eval (0 : Fin 6 → K)) hcomb
        rw [map_add, heval0_hom1 _ hhom_L, MvPolynomial.eval_C, zero_add, map_zero] at hc_zero
        rw [hc_zero, map_zero, add_zero] at hcomb
        exact hcomb
      funext r; fin_cases r
      · simpa [M₃, A0_top, Matrix.mulVec, dotProduct] using row_ev2 0
      · simpa [M₃, A0_top, Matrix.mulVec, dotProduct] using row_ev2 1
      · simpa [M₃, C0_bot, Matrix.mulVec, dotProduct] using row_ev2 ⟨2 + i₀.val, by omega⟩
    have hw2_zero : ∀ r : Fin 3, w2 r = 0 := fun r => by
      have hmat : M₃ * Matrix.of (fun (s : Fin 3) (_ : Fin 1) => (C (w2 s) : GapB.QIrred.P6 K)) = 0 := by
        apply Matrix.ext; intro i j; fin_cases j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hM3_w2 i
      have h0 := eq_zero_of_mul_eq_zero_of_det_ne_zero M₃ _ hM3_det_ne hmat
      have hCr : (C (w2 r) : GapB.QIrred.P6 K) = 0 := by simpa using congrFun (congrFun h0 r) 0
      simpa using congrArg (MvPolynomial.eval 0) hCr
    have hv'_tail0 : ∀ r : Fin 3, v' r.succ = 0 := fun r => by
      rw [hv'_tail_split r, hw1_zero r, hw2_zero r]; simp
    have hv'0_eq0 : v' 0 = 0 := by
      have h := congrFun hA'v' 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      simp [hv'_tail0, hA'_col0.2.1] at h
      exact h.resolve_left GapB.QIrred.Y1_ne_zero
    apply hv'_ne; funext idx
    cases idx using Fin.cases with
    | zero => exact hv'0_eq0
    | succ r => exact hv'_tail0 r

/-! ### Main Theorem: Proposition 4.4 (Part 2) in `P6 K` and `R6S K` -/

set_option maxHeartbeats 800000 in
/-- **Proposition 4.4 (Part 2, `P6 K` coordinates)**:
    `TMat X3 X4 Y1 Y2 Y3 Y4` admits no width-4 homogeneous degree-1 factorization `A * B = TMat`
    with a nonzero homogeneous degree-1 right kernel vector `A *ᵥ v = 0` (`(2 : K) ≠ 0`). -/
theorem prop44_part2_no_width4_deg1_ker_P6 (h2 : (2 : K) ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K))
    (v : Fin 4 → GapB.QIrred.P6 K)
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hv1 : ∀ r, (v r).IsHomogeneous 1)
    (hv_ne : v ≠ 0)
    (hAB : A * B = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4)
    (hAv : A *ᵥ v = 0) :
    False := by
  -- 1. By Cauchy-Binet on rows {0,1,2} and cols {0,1,2}, A[{0,1,2}, :] has a nonzero 3×3 minor
  let P : Matrix (Fin 3) (Fin 4) (GapB.QIrred.P6 K) := A.submatrix ![0, 1, 2] id
  let Q : Matrix (Fin 4) (Fin 3) (GapB.QIrred.P6 K) := B.submatrix id ![0, 1, 2]
  have hPQ : P * Q = (GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4).submatrix ![0, 1, 2] ![0, 1, 2] := by
    rw [← hAB]; apply Matrix.ext; intro i j; simp only [P, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have ⟨k, hk_det⟩ : ∃ k : Fin 4, (P.submatrix id k.succAbove).det ≠ 0 := by
    by_contra hall; push Not at hall
    have hdet := cauchy_binet_3x4 P Q
    simp [hall] at hdet
    rw [hPQ] at hdet
    exact TMat_P6_minor_012_ne_zero h2 hdet
  let Pk : Matrix (Fin 3) (Fin 3) (GapB.QIrred.P6 K) := P.submatrix id k.succAbove
  have hPk_split : ∀ u : Fin 4 → GapB.QIrred.P6 K,
      P *ᵥ u = Pk *ᵥ (u ∘ k.succAbove) + (u k) • (fun i => P i k) := fun u => by
    funext i
    simp [Matrix.mulVec, dotProduct, Pk, Fin.sum_univ_succAbove _ k, add_comm, mul_comm]
  have hPv : P *ᵥ v = 0 := by
    funext i; exact congrFun hAv (![0, 1, 2] i)
  have hvk_ne : v k ≠ 0 := by
    intro hvk0
    have h1 := hPk_split v
    rw [hPv, hvk0, zero_smul, add_zero] at h1
    have hmat : Pk * Matrix.of (fun (i : Fin 3) (_ : Fin 1) => (v ∘ k.succAbove) i) = 0 := by
      apply Matrix.ext; intro i j; fin_cases j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun h1.symm i
    have h0 := eq_zero_of_mul_eq_zero_of_det_ne_zero Pk _ hk_det hmat
    apply hv_ne; funext r
    refine Fin.succAboveCases k hvk0 (fun s => ?_) r
    simpa using congrFun (congrFun h0 s) 0
  -- 2. Apply same kernel relation to w := B *ᵥ κ (since A *ᵥ (B *ᵥ κ) = TMat *ᵥ κ = 0)
  let κ : Fin 4 → GapB.QIrred.P6 K := GapB.KerSpan.kappaHomog GapB.QIrred.X3 GapB.QIrred.X4
  let w : Fin 4 → GapB.QIrred.P6 K := B *ᵥ κ
  have hAw : A *ᵥ w = 0 := by
    dsimp [w, κ]
    rw [Matrix.mulVec_mulVec, hAB]
    exact GapB.KerSpan.TMat_mulVec_kappaHomog _ _ _ _ _ _
  have hPw : P *ᵥ w = 0 := by
    funext i; exact congrFun hAw (![0, 1, 2] i)
  have hvw_prop : ∀ r : Fin 4, v k * w r = w k * v r := by
    have hv_sp := hPk_split v; rw [hPv] at hv_sp
    have hw_sp := hPk_split w; rw [hPw] at hw_sp
    have hdiff : Pk *ᵥ ((v k) • (w ∘ k.succAbove) - (w k) • (v ∘ k.succAbove)) = 0 := by
      have h1 := congrArg ((v k) • ·) hw_sp.symm
      have h2 := congrArg ((w k) • ·) hv_sp.symm
      simp only [smul_add, ← Matrix.mulVec_smul, smul_zero, smul_smul] at h1 h2
      rw [Matrix.mulVec_sub]
      funext i
      have hi1 := congrFun h1 i
      have hi2 := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
      linear_combination hi1 - hi2
    have hmat : Pk * Matrix.of (fun (i : Fin 3) (_ : Fin 1) => ((v k) • (w ∘ k.succAbove) - (w k) • (v ∘ k.succAbove)) i) = 0 := by
      apply Matrix.ext; intro i j; fin_cases j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hdiff i
    have h0 := eq_zero_of_mul_eq_zero_of_det_ne_zero Pk _ hk_det hmat
    intro r
    refine Fin.succAboveCases k (mul_comm _ _) (fun s => ?_) r
    have hs : v k * w (k.succAbove s) - w k * v (k.succAbove s) = 0 := by
      simpa using congrFun (congrFun h0 s) 0
    exact sub_eq_zero.mp hs
  -- 3. Since v is not C ∘ c * v k (by no_const_right_ker_width4_P6), Prime (v k) divides w k
  have hnot_all_dvd : ∃ r : Fin 4, ¬ (v k ∣ v r) := by
    by_contra hall; push Not at hall
    have hc : ∀ r : Fin 4, ∃ cr : K, v r = C cr * v k := fun r =>
      eq_C_mul_of_homog1_dvd_homog1 (hv1 k) hvk_ne (hv1 r) (hall r)
    choose c hc_eq using hc
    have hAc : A *ᵥ (fun r => C (c r)) = 0 := by
      funext i
      have hi := congrFun hAv i
      have hfac : v k * (∑ r : Fin 4, A i r * C (c r)) = 0 := by
        calc v k * (∑ r : Fin 4, A i r * C (c r))
            = ∑ r : Fin 4, A i r * (C (c r) * v k) := by rw [Finset.mul_sum]; congr 1; ext r; ring
          _ = (A *ᵥ v) i := by rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun r _ => by rw [hc_eq r]
          _ = 0 := hi
      exact (mul_eq_zero.mp hfac).resolve_left hvk_ne
    have hc0 := no_const_right_ker_width4_P6 A B hA1 hB1 hAB c hAc
    apply hv_ne; funext r; simp [hc_eq r, hc0]
  rcases hnot_all_dvd with ⟨r₁, hr₁_ndvd⟩
  have hvk_prime : Prime (v k) := prime_of_homog1_ne_zero (v k) (hv1 k) hvk_ne
  have hvk_dvd_wk : v k ∣ w k :=
    (hvk_prime.dvd_or_dvd ⟨w r₁, (hvw_prop r₁).symm⟩).resolve_right hr₁_ndvd
  rcases hvk_dvd_wk with ⟨h, hwk_eq⟩
  have hw_eq_hv : ∀ r : Fin 4, w r = h * v r := fun r => by
    have h1 := hvw_prop r
    rw [hwk_eq] at h1
    have h2 : v k * (w r - h * v r) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hvk_ne)
  -- 4. Either h = 0 (direct Subcase B) or h is homogeneous of degree 1
  by_cases hh0 : h = 0
  · have hBκ0 : B *ᵥ κ = 0 := funext fun r => by change w r = 0; rw [hw_eq_hv r, hh0, zero_mul]
    exact prop44_subcase_B_kappa_zero A B v hA1 hB1 hv1 hv_ne hAB hAv hBκ0
  · have hw_hom2 : ∀ r : Fin 4, (w r).IsHomogeneous 2 := fun r => by
      have hw_exp : w r = B r 2 * GapB.QIrred.X3 - B r 3 * GapB.QIrred.X4 := by
        simp [w, κ, GapB.KerSpan.kappaHomog, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      rw [hw_exp]
      exact ((hB1 r 2).mul (isHomogeneous_X K 0)).sub ((hB1 r 3).mul (isHomogeneous_X K 1))
    have hh1 : h.IsHomogeneous 1 :=
      isHomogeneous_one_of_mul_isHomogeneous_two (hv1 k) hvk_ne
        (by rw [mul_comm, ← hw_eq_hv k]; exact hw_hom2 k)
    -- Split h = α X3 + β X4 + h' where h' = πx0 h sets X3 = X4 = 0
    let πx0 : GapB.QIrred.P6 K →+* GapB.QIrred.P6 K :=
      (MvPolynomial.aeval (fun m : Fin 6 =>
        if m = 0 ∨ m = 1 then (0 : GapB.QIrred.P6 K) else X m)).toRingHom
    by_cases hh' : πx0 h ≠ 0
    · -- Subcase A: πx0 (w r) = 0 and πx0 h ≠ 0 implies πx0 (v r) = 0, so v ∈ span(X3, X4)⁴
      have hv_in_X34 : ∀ r : Fin 4,
          v r = C ((linFormOfHomog1 (v r)).x3) * GapB.QIrred.X3 +
                C ((linFormOfHomog1 (v r)).x4) * GapB.QIrred.X4 := fun r => by
        have hwr0 : πx0 (w r) = 0 := by
          have hw_exp : w r = B r 2 * GapB.QIrred.X3 - B r 3 * GapB.QIrred.X4 := by
            simp [w, κ, GapB.KerSpan.kappaHomog, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
          rw [hw_exp]; simp [πx0, GapB.QIrred.X3, GapB.QIrred.X4]
        have hπ_eq := congrArg πx0 (hw_eq_hv r)
        rw [hwr0, map_mul] at hπ_eq
        have hvr0 : πx0 (v r) = 0 := (mul_eq_zero.mp hπ_eq.symm).resolve_left hh'
        have hvL := (linFormOfHomog1_toPoly (v r) (hv1 r)).symm
        have hπL : πx0 (v r) =
            C (linFormOfHomog1 (v r)).y1 * GapB.QIrred.Y1 +
            C (linFormOfHomog1 (v r)).y2 * GapB.QIrred.Y2 +
            C (linFormOfHomog1 (v r)).y3 * GapB.QIrred.Y3 +
            C (linFormOfHomog1 (v r)).y4 * GapB.QIrred.Y4 := by
          conv_lhs => rw [hvL]
          simp [πx0, GapB.QIrred.LinForm.toPoly,
                GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
                GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
                show ((0 : Fin 6) = 0 ∨ (0 : Fin 6) = 1) by decide,
                show ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 1) by decide,
                show ¬((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1) by decide,
                show ¬((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1) by decide,
                show ¬((4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1) by decide,
                show ¬((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1) by decide]
        rw [hvr0] at hπL
        have hy1 : (linFormOfHomog1 (v r)).y1 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (2 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        have hy2 : (linFormOfHomog1 (v r)).y2 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (3 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        have hy3 : (linFormOfHomog1 (v r)).y3 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (4 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        have hy4 : (linFormOfHomog1 (v r)).y4 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (5 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        conv_lhs => rw [hvL]
        simp [GapB.QIrred.LinForm.toPoly, GapB.QIrred.X3, GapB.QIrred.X4,
          GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
          hy1, hy2, hy3, hy4]
      let p₁ : Fin 4 → K := fun r => (linFormOfHomog1 (v r)).x3
      let p₂ : Fin 4 → K := fun r => (linFormOfHomog1 (v r)).x4
      have hind : ∀ a₁ a₂ : K, a₁ • p₁ + a₂ • p₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
        intro a₁ a₂ hcomb
        by_contra hnot
        have hor : a₁ ≠ 0 ∨ a₂ ≠ 0 := by tauto
        rcases hor with ha₁ | ha₂
        · have hp1_eq : ∀ r, p₁ r = (- a₁⁻¹ * a₂) * p₂ r := fun r => by
            have hr : a₁ * p₁ r + a₂ * p₂ r = 0 := by simpa using congrFun hcomb r
            calc p₁ r = a₁⁻¹ * (a₁ * p₁ r) := by rw [← mul_assoc, inv_mul_cancel₀ ha₁, one_mul]
              _ = a₁⁻¹ * (- a₂ * p₂ r) := by congr 1; linear_combination hr
              _ = (- a₁⁻¹ * a₂) * p₂ r := by ring
          let ℓ0 : GapB.QIrred.P6 K := C (- a₁⁻¹ * a₂) * GapB.QIrred.X3 + GapB.QIrred.X4
          have hℓ0_ne : ℓ0 ≠ 0 := by
            intro h0
            have := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0, 0] : Fin 6 → K)) h0
            simp [ℓ0, GapB.QIrred.X3, GapB.QIrred.X4] at this
          have hv_prop : ∀ r, v r = C (p₂ r) * ℓ0 := fun r => by
            rw [hv_in_X34 r]; change C (p₁ r) * _ + C (p₂ r) * _ = _
            rw [hp1_eq r, map_mul]; simp [ℓ0]; ring
          have hAp2 : A *ᵥ (fun r => C (p₂ r)) = 0 := by
            funext i
            have hi := congrFun hAv i
            have hfac : ℓ0 * (∑ r : Fin 4, A i r * C (p₂ r)) = 0 := by
              calc ℓ0 * (∑ r : Fin 4, A i r * C (p₂ r))
                  = ∑ r : Fin 4, A i r * (C (p₂ r) * ℓ0) := by rw [Finset.mul_sum]; congr 1; ext r; ring
                _ = (A *ᵥ v) i := by simp [Matrix.mulVec, dotProduct, hv_prop]
                _ = 0 := hi
            exact (mul_eq_zero.mp hfac).resolve_left hℓ0_ne
          have hp2_0 := no_const_right_ker_width4_P6 A B hA1 hB1 hAB p₂ hAp2
          apply hv_ne; funext r; simp [hv_prop r, hp2_0]
        · have hp2_eq : ∀ r, p₂ r = (- a₂⁻¹ * a₁) * p₁ r := fun r => by
            have hr : a₁ * p₁ r + a₂ * p₂ r = 0 := by simpa using congrFun hcomb r
            calc p₂ r = a₂⁻¹ * (a₂ * p₂ r) := by rw [← mul_assoc, inv_mul_cancel₀ ha₂, one_mul]
              _ = a₂⁻¹ * (- a₁ * p₁ r) := by congr 1; linear_combination hr
              _ = (- a₂⁻¹ * a₁) * p₁ r := by ring
          let ℓ0 : GapB.QIrred.P6 K := GapB.QIrred.X3 + C (- a₂⁻¹ * a₁) * GapB.QIrred.X4
          have hℓ0_ne : ℓ0 ≠ 0 := by
            intro h0
            have := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → K)) h0
            simp [ℓ0, GapB.QIrred.X3, GapB.QIrred.X4] at this
          have hv_prop : ∀ r, v r = C (p₁ r) * ℓ0 := fun r => by
            rw [hv_in_X34 r]; change C (p₁ r) * _ + C (p₂ r) * _ = _
            rw [hp2_eq r, map_mul]; simp [ℓ0]; ring
          have hAp1 : A *ᵥ (fun r => C (p₁ r)) = 0 := by
            funext i
            have hi := congrFun hAv i
            have hfac : ℓ0 * (∑ r : Fin 4, A i r * C (p₁ r)) = 0 := by
              calc ℓ0 * (∑ r : Fin 4, A i r * C (p₁ r))
                  = ∑ r : Fin 4, A i r * (C (p₁ r) * ℓ0) := by rw [Finset.mul_sum]; congr 1; ext r; ring
                _ = (A *ᵥ v) i := by simp [Matrix.mulVec, dotProduct, hv_prop]
                _ = 0 := hi
            exact (mul_eq_zero.mp hfac).resolve_left hℓ0_ne
          have hp1_0 := no_const_right_ker_width4_P6 A B hA1 hB1 hAB p₁ hAp1
          apply hv_ne; funext r; simp [hv_prop r, hp1_0]
      obtain ⟨G, Ginv, hGR, _, hGcol0, hGcol1⟩ := extend_two_cols01_fin4 hind
      let A' := A * G.map C
      let B' := Ginv.map C * B
      have hA'1 : ∀ i r, (A' i r).IsHomogeneous 1 := fun i r => by
        dsimp [A']; rw [Matrix.mul_apply]
        refine IsHomogeneous.sum _ _ _ fun s _ => ?_
        rw [Matrix.map_apply, mul_comm]; exact (hA1 i s).C_mul _
      have hB'1 : ∀ r j, (B' r j).IsHomogeneous 1 := fun r j => by
        dsimp [B']; rw [Matrix.mul_apply]
        refine IsHomogeneous.sum _ _ _ fun s _ => ?_
        rw [Matrix.map_apply]; exact (hB1 s j).C_mul _
      have hGG_C : G.map (C : K → GapB.QIrred.P6 K) * Ginv.map C = 1 := by
        calc G.map (C : K → GapB.QIrred.P6 K) * Ginv.map C
            = (G * Ginv).map C := by
              apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
          _ = (1 : Matrix (Fin 4) (Fin 4) K).map C := by rw [hGR]
          _ = 1 := by apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      have hA'B' : A' * B' = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
          GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
        calc A' * B' = A * (G.map C * Ginv.map C) * B := by simp [A', B', Matrix.mul_assoc]
          _ = A * B := by rw [hGG_C, Matrix.mul_one]
          _ = _ := hAB
      have hGv : G.map C *ᵥ ![GapB.QIrred.X3, GapB.QIrred.X4, 0, 0] = v := by
        funext r
        rw [hv_in_X34 r]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hGcol0 r, hGcol1 r, p₁, p₂]
      have hA'v0 : A' *ᵥ ![GapB.QIrred.X3, GapB.QIrred.X4, 0, 0] = 0 := by
        dsimp [A']
        rw [← Matrix.mulVec_mulVec, hGv, hAv]
      exact prop44_subcase_v_X3_X4 h2 A' B' hA'1 hB'1 hA'B' hA'v0
    · -- Subcase B: πx0 h = 0, so h = C α * X3 + C β * X4; shift B' := B - vecMulVec v ![0, 0, C α, -C β]
      push Not at hh'
      let α : K := (linFormOfHomog1 h).x3
      let β : K := (linFormOfHomog1 h).x4
      have hh_eq : h = C α * GapB.QIrred.X3 + C β * GapB.QIrred.X4 := by
        have hhL := (linFormOfHomog1_toPoly h hh1).symm
        have hπL : πx0 h =
            C (linFormOfHomog1 h).y1 * GapB.QIrred.Y1 +
            C (linFormOfHomog1 h).y2 * GapB.QIrred.Y2 +
            C (linFormOfHomog1 h).y3 * GapB.QIrred.Y3 +
            C (linFormOfHomog1 h).y4 * GapB.QIrred.Y4 := by
          conv_lhs => rw [hhL]
          simp [πx0, GapB.QIrred.LinForm.toPoly,
                GapB.QIrred.X3, GapB.QIrred.X4, GapB.QIrred.Y1,
                GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
                show ((0 : Fin 6) = 0 ∨ (0 : Fin 6) = 1) by decide,
                show ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 1) by decide,
                show ¬((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1) by decide,
                show ¬((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1) by decide,
                show ¬((4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1) by decide,
                show ¬((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1) by decide]
        rw [hh'] at hπL
        have hy1 : (linFormOfHomog1 h).y1 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (2 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        have hy2 : (linFormOfHomog1 h).y2 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (3 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        have hy3 : (linFormOfHomog1 h).y3 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (4 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        have hy4 : (linFormOfHomog1 h).y4 = 0 := by
          have hc := congrArg (fun p : GapB.QIrred.P6 K => p.coeff (Finsupp.single (5 : Fin 6) 1)) hπL
          simpa [GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4] using hc.symm
        conv_lhs => rw [hhL]
        simp [GapB.QIrred.LinForm.toPoly, GapB.QIrred.X3, GapB.QIrred.X4,
          GapB.QIrred.Y1, GapB.QIrred.Y2, GapB.QIrred.Y3, GapB.QIrred.Y4,
          α, β, hy1, hy2, hy3, hy4]
      let γ : Fin 4 → GapB.QIrred.P6 K := ![0, 0, C α, - C β]
      let B_sh : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K) := B - Matrix.vecMulVec v γ
      have hBsh1 : ∀ r j, (B_sh r j).IsHomogeneous 1 := fun r j => by
        dsimp [B_sh, Matrix.vecMulVec]
        refine (hB1 r j).sub ?_
        fin_cases j
        · change (v r * 0).IsHomogeneous 1; rw [mul_zero]; exact isHomogeneous_zero _ _ _
        · change (v r * 0).IsHomogeneous 1; rw [mul_zero]; exact isHomogeneous_zero _ _ _
        · change (v r * C α).IsHomogeneous 1; rw [mul_comm]; exact (hv1 r).C_mul α
        · change (v r * -C β).IsHomogeneous 1; rw [← map_neg, mul_comm]; exact (hv1 r).C_mul (-β)
      have hABsh : A * B_sh = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
          GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
        have hAv_γ : A * Matrix.vecMulVec v γ = 0 := by
          apply Matrix.ext; intro i j
          have hi : ∑ r : Fin 4, A i r * v r = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
          simp only [Matrix.mul_apply, Matrix.vecMulVec]
          calc
            (∑ r : Fin 4, A i r * (v r * γ j)) =
                (∑ r : Fin 4, A i r * v r) * γ j := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro r hr
                  ring
            _ = 0 := by rw [hi, zero_mul]

        rw [Matrix.mul_sub, hAv_γ, sub_zero, hAB]
      have hBsh_κ : B_sh *ᵥ κ = 0 := by
        funext r
        have hw_r := hw_eq_hv r
        simp only [B_sh, Matrix.sub_mulVec, Pi.sub_apply]
        change w r - (Matrix.vecMulVec v γ *ᵥ κ) r = 0
        have hvγ_κ : (Matrix.vecMulVec v γ *ᵥ κ) r = h * v r := by
          simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
                γ, κ, GapB.KerSpan.kappaHomog, hh_eq]
          ring
        rw [hw_r, hvγ_κ, sub_self]
      exact prop44_subcase_B_kappa_zero A B_sh v hA1 hBsh1 hv1 hv_ne hABsh hAv hBsh_κ

/-- Left-kernel corollary in `P6 K` via transposition (`TMatᵀ = TMat`). -/
theorem prop44_part2_no_width4_deg1_left_ker_P6 (h2 : (2 : K) ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) (GapB.QIrred.P6 K))
    (w : Fin 4 → GapB.QIrred.P6 K)
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hw1 : ∀ r, (w r).IsHomogeneous 1)
    (hw_ne : w ≠ 0)
    (hAB : A * B = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4)
    (hwB : w ᵥ* B = 0) :
    False := by
  have hBT_AT : Bᵀ * Aᵀ = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
    rw [← Matrix.transpose_mul, hAB]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [GapB.KerSpan.TMat]
  have hBTw : Bᵀ *ᵥ w = 0 := by
    funext j; simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hwB j
  exact prop44_part2_no_width4_deg1_ker_P6 h2 Bᵀ Aᵀ w
    (fun i r => hB1 r i) (fun r j => hA1 j r) hw1 hw_ne hBT_AT hBTw

/-- **Proposition 4.4 (Part 2, `R6S K` coordinates)**:
    On `S = {x₁ = x₂ = 0}`, `TMat_S K` admits NO width-4 homogeneous degree-1 factorization
    `A * B = TMat_S K` with a nonzero homogeneous degree-1 right kernel vector `A *ᵥ v = 0`. -/
theorem prop44_part2_no_width4_deg1_ker (h2 : (2 : K) ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) (R6S K))
    (v : Fin 4 → R6S K)
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hv1 : ∀ r, (v r).IsHomogeneous 1)
    (hv_ne : v ≠ 0)
    (hAB : A * B = TMat_S K)
    (hAv : A *ᵥ v = 0) :
    False := by
  let ψ : R6S K →+* GapB.QIrred.P6 K := (MvPolynomial.renameEquiv K s2ToS3Equiv).toRingHom
  have hψ_inj : Function.Injective ψ := (MvPolynomial.renameEquiv K s2ToS3Equiv).injective
  have hAB' : A.map ψ * B.map ψ = GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
      GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
    have hmul : A.map ψ * B.map ψ = (A * B).map ψ := by
      apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmul, hAB]; exact TMat_S_map_s2ToS3
  have hv'_ne : (fun r => ψ (v r)) ≠ 0 := fun h0 =>
    hv_ne (funext fun r => hψ_inj (by simpa using congrFun h0 r))
  have hAv' : A.map ψ *ᵥ (fun r => ψ (v r)) = 0 := by
    funext i
    have hi := congrArg ψ (congrFun hAv i)
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
  exact prop44_part2_no_width4_deg1_ker_P6 h2 (A.map ψ) (B.map ψ) (fun r => ψ (v r))
    (fun i r => (hA1 i r).rename_isHomogeneous)
    (fun r j => (hB1 r j).rename_isHomogeneous)
    (fun r => (hv1 r).rename_isHomogeneous) hv'_ne hAB' hAv'

/-- Left-kernel corollary in `R6S K` coordinates (`w ᵥ* B = 0`). -/
theorem prop44_part2_no_width4_deg1_left_ker (h2 : (2 : K) ≠ 0)
    (A B : Matrix (Fin 4) (Fin 4) (R6S K))
    (w : Fin 4 → R6S K)
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hw1 : ∀ r, (w r).IsHomogeneous 1)
    (hw_ne : w ≠ 0)
    (hAB : A * B = TMat_S K)
    (hwB : w ᵥ* B = 0) :
    False := by
  have hBT_AT : Bᵀ * Aᵀ = TMat_S K := by
    rw [← Matrix.transpose_mul, hAB, TMat_S_transpose]
  have hBTw : Bᵀ *ᵥ w = 0 := by
    funext j; simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hwB j
  exact prop44_part2_no_width4_deg1_ker h2 Bᵀ Aᵀ w
    (fun i r => hB1 r i) (fun r j => hA1 j r) hw1 hw_ne hBT_AT hBTw

end Helpers

end

end Perm4S2
