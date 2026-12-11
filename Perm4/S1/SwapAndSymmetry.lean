import Mathlib
import Perm4.S1.Core

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

noncomputable section

/-- 8변수 인덱스: 0..3은 x₁..x₄, 4..7은 y₁..y₄ -/
abbrev idxX (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩
abbrev idxY (i : Fin 4) : Fin 8 := ⟨i.val + 4, by omega⟩

abbrev X8 (K : Type*) [CommRing K] (i : Fin 4) : MvPolynomial (Fin 8) K := X (idxX i)
abbrev Y8 (K : Type*) [CommRing K] (i : Fin 4) : MvPolynomial (Fin 8) K := X (idxY i)

structure LinearForm8 (K : Type*) [CommRing K] where
  α : Fin 4 → K
  β : Fin 4 → K

def LinearForm8.isZero {K : Type*} [CommRing K] (ℓ : LinearForm8 K) : Prop :=
  ℓ.α = 0 ∧ ℓ.β = 0

def LinearForm8.toPoly {K : Type*} [CommRing K] (ℓ : LinearForm8 K) :
    MvPolynomial (Fin 8) K :=
  ∑ i : Fin 4, C (ℓ.α i) * X8 K i + ∑ j : Fin 4, C (ℓ.β j) * Y8 K j

def LinearForm8.smul {K : Type*} [CommRing K] (s : K) (ℓ : LinearForm8 K) : LinearForm8 K :=
  ⟨fun i => s * ℓ.α i, fun j => s * ℓ.β j⟩

lemma LinearForm8.smul_toPoly {K : Type*} [CommRing K] (s : K) (ℓ : LinearForm8 K) :
    (ℓ.smul s).toPoly = C s * ℓ.toPoly := by
  simp only [LinearForm8.toPoly, LinearForm8.smul, map_mul, mul_add, Finset.mul_sum, mul_assoc]

structure Width5Factorization (K : Type*) [Field K] (ℓ : LinearForm8 K) where
  A : Matrix (Fin 4) (Fin 5) (LinearForm8 K)
  B : Matrix (Fin 5) (Fin 4) (LinearForm8 K)
  factor_mod_ell :
    ∀ i l : Fin 4,
      ∃ q : MvPolynomial (Fin 8) K,
        T_mat (X8 K) (Y8 K) i l -
        ∑ r : Fin 5, (A i r).toPoly * (B r l).toPoly =
        ℓ.toPoly * q

/-! ### 2-1. x ↔ y 대칭 -/

def swapPermFun (m : Fin 8) : Fin 8 :=
  if h : m.val < 4 then ⟨m.val + 4, by omega⟩ else ⟨m.val - 4, by omega⟩

def swapPerm : Equiv.Perm (Fin 8) where
  toFun := swapPermFun
  invFun := swapPermFun
  left_inv m := by fin_cases m <;> rfl
  right_inv m := by fin_cases m <;> rfl

lemma swapPerm_idxX (i : Fin 4) : swapPerm (idxX i) = idxY i := by
  fin_cases i <;> rfl

lemma swapPerm_idxY (i : Fin 4) : swapPerm (idxY i) = idxX i := by
  fin_cases i <;> rfl

lemma rename_swapPerm_toPoly {K : Type*} [CommRing K] (ℓ : LinearForm8 K) :
    MvPolynomial.rename swapPerm ℓ.toPoly = (LinearForm8.mk ℓ.β ℓ.α).toPoly := by
  simp only [LinearForm8.toPoly, X8, Y8, map_add, map_sum, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X, swapPerm_idxX, swapPerm_idxY]
  rw [add_comm]

lemma rename_swapPerm_T_mat {K : Type*} [CommRing K] (i l : Fin 4) :
    MvPolynomial.rename swapPerm (T_mat (X8 K) (Y8 K) i l) = T_mat (X8 K) (Y8 K) i l := by
  have hmap : MvPolynomial.rename swapPerm (T_mat (X8 K) (Y8 K) i l) =
      T_mat (Y8 K) (X8 K) i l := by
    unfold T_mat
    simp only [Matrix.of_apply]
    split_ifs
    · simp
    · simp only [map_sum, X8, Y8]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [swapPerm_idxX, swapPerm_idxY]
  rw [hmap, T_mat_swap_xy]

def Width5Factorization.swapXY {K : Type*} [Field K] {ℓ : LinearForm8 K}
    (F : Width5Factorization K ℓ) :
    Width5Factorization K ⟨ℓ.β, ℓ.α⟩ where
  A i r := ⟨(F.A i r).β, (F.A i r).α⟩
  B r l := ⟨(F.B r l).β, (F.B r l).α⟩
  factor_mod_ell i l := by
    rcases F.factor_mod_ell i l with ⟨q, hq⟩
    refine ⟨MvPolynomial.rename swapPerm q, ?_⟩
    have h := congrArg (MvPolynomial.rename swapPerm) hq
    simp only [map_sub, map_sum, map_mul, rename_swapPerm_T_mat, rename_swapPerm_toPoly] at h
    exact h

/-! ### 2-2. S₄ 치환 불변성 -/

def perm8Fun (σ : Equiv.Perm (Fin 4)) (m : Fin 8) : Fin 8 :=
  if h : m.val < 4 then idxX (σ ⟨m.val, h⟩) else idxY (σ ⟨m.val - 4, by omega⟩)

def perm8 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) where
  toFun := perm8Fun σ
  invFun := perm8Fun σ⁻¹
  left_inv m := by
    by_cases h : m.val < 4
    · simp [perm8Fun, h, idxX, (σ ⟨m.val, h⟩).isLt]
    · have hge : ¬ (σ ⟨m.val - 4, by omega⟩).val + 4 < 4 := by omega
      apply Fin.ext
      simp only [perm8Fun, h, ↓reduceDIte, idxY, hge]
      have hsub : (⟨(σ ⟨m.val - 4, by omega⟩).val + 4 - 4, by omega⟩ : Fin 4) =
          σ ⟨m.val - 4, by omega⟩ := Fin.ext (by simp)
      have hinv : σ⁻¹ (σ ⟨m.val - 4, by omega⟩) = ⟨m.val - 4, by omega⟩ :=
        σ.symm_apply_apply _
      change (σ⁻¹ ⟨(σ ⟨m.val - 4, by omega⟩).val + 4 - 4, by omega⟩).val + 4 = m.val
      rw [hsub, hinv]
      dsimp only; omega
  right_inv m := by
    by_cases h : m.val < 4
    · simp [perm8Fun, h, idxX]
    · have hge : ¬ (σ⁻¹ ⟨m.val - 4, by omega⟩).val + 4 < 4 := by omega
      apply Fin.ext
      simp only [perm8Fun, h, ↓reduceDIte, idxY, hge]
      have hsub : (⟨(σ⁻¹ ⟨m.val - 4, by omega⟩).val + 4 - 4, by omega⟩ : Fin 4) =
          σ⁻¹ ⟨m.val - 4, by omega⟩ := Fin.ext (by simp)
      have hinv : σ (σ⁻¹ ⟨m.val - 4, by omega⟩) = ⟨m.val - 4, by omega⟩ :=
        σ.apply_symm_apply _
      change (σ ⟨(σ⁻¹ ⟨m.val - 4, by omega⟩).val + 4 - 4, by omega⟩).val + 4 = m.val
      rw [hsub, hinv]
      dsimp only; omega

lemma perm8_idxX (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    perm8 σ (idxX i) = idxX (σ i) := by
  simp [perm8, perm8Fun, idxX, i.isLt]

lemma perm8_idxY (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    perm8 σ (idxY i) = idxY (σ i) := by
  have h : ¬ i.val + 4 < 4 := by omega
  simp [perm8, perm8Fun, idxY, h]

lemma rename_perm8_inv_toPoly {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin 4)) (ℓ : LinearForm8 K) :
    MvPolynomial.rename (perm8 σ⁻¹) ℓ.toPoly =
      (LinearForm8.mk (ℓ.α ∘ σ) (ℓ.β ∘ σ)).toPoly := by
  simp only [LinearForm8.toPoly, X8, Y8, map_add, map_sum, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X, perm8_idxX, perm8_idxY]
  congr 1
  · rw [← Equiv.sum_comp σ]; simp [Function.comp_apply]
  · rw [← Equiv.sum_comp σ]; simp [Function.comp_apply]

lemma rename_perm8_inv_T_mat {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin 4)) (i l : Fin 4) :
    MvPolynomial.rename (perm8 σ⁻¹) (T_mat (X8 K) (Y8 K) (σ i) (σ l)) =
      T_mat (X8 K) (Y8 K) i l := by
  have hmap : MvPolynomial.rename (perm8 σ⁻¹) (T_mat (X8 K) (Y8 K) (σ i) (σ l)) =
      T_mat (X8 K ∘ (σ⁻¹ : Equiv.Perm (Fin 4))) (Y8 K ∘ (σ⁻¹ : Equiv.Perm (Fin 4))) (σ i) (σ l) := by
    unfold T_mat
    simp only [Matrix.of_apply]
    split_ifs
    · simp
    · simp only [map_sum, X8, Y8, Function.comp_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [perm8_idxX, perm8_idxY]
  rw [hmap, T_mat_perm]
  simp

def Width5Factorization.perm {K : Type*} [Field K] {ℓ : LinearForm8 K}
    (F : Width5Factorization K ℓ) (σ : Equiv.Perm (Fin 4)) :
    Width5Factorization K ⟨ℓ.α ∘ σ, ℓ.β ∘ σ⟩ where
  A i r := ⟨(F.A (σ i) r).α ∘ σ, (F.A (σ i) r).β ∘ σ⟩
  B r l := ⟨(F.B r (σ l)).α ∘ σ, (F.B r (σ l)).β ∘ σ⟩
  factor_mod_ell i l := by
    rcases F.factor_mod_ell (σ i) (σ l) with ⟨q, hq⟩
    refine ⟨MvPolynomial.rename (perm8 σ⁻¹) q, ?_⟩
    have h := congrArg (MvPolynomial.rename (perm8 σ⁻¹)) hq
    simp only [map_sub, map_sum, map_mul, rename_perm8_inv_T_mat, rename_perm8_inv_toPoly] at h
    exact h

/-! ### 2-3. (Kˣ)⁴ 스케일링 불변성 및 Part B Step 1 정규형 환원 -/

noncomputable def scaleAlgHom {K : Type*} [Field K] (c : Fin 4 → K) :
    MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  MvPolynomial.aeval fun m =>
    if h : m.val < 4 then C (c ⟨m.val, h⟩) * X m
    else C (c ⟨m.val - 4, by omega⟩) * X m

lemma scaleAlgHom_X8 {K : Type*} [Field K] (c : Fin 4 → K) (i : Fin 4) :
    scaleAlgHom c (X8 K i) = C (c i) * X8 K i := by
  simp [scaleAlgHom, X8, idxX, i.isLt]

lemma scaleAlgHom_Y8 {K : Type*} [Field K] (c : Fin 4 → K) (i : Fin 4) :
    scaleAlgHom c (Y8 K i) = C (c i) * Y8 K i := by
  have h : ¬ i.val + 4 < 4 := by omega
  simp [scaleAlgHom, Y8, idxY, h]

lemma scaleAlgHom_toPoly {K : Type*} [Field K] (c : Fin 4 → K) (ℓ : LinearForm8 K) :
    scaleAlgHom c ℓ.toPoly =
      (LinearForm8.mk (fun i => ℓ.α i * c i) (fun j => ℓ.β j * c j)).toPoly := by
  rw [LinearForm8.toPoly, LinearForm8.toPoly, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, scaleAlgHom_X8]
    have hC : scaleAlgHom c (C (ℓ.α i)) = C (ℓ.α i) := by
      simp [scaleAlgHom]
    rw [hC, map_mul]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, scaleAlgHom_Y8]
    have hC : scaleAlgHom c (C (ℓ.β i)) = C (ℓ.β i) := by
      simp [scaleAlgHom]
    rw [hC, map_mul]; ring

lemma T_mat_scale_poly {K : Type*} [Field K] (c : Fin 4 → K) (hc : ∀ m, c m ≠ 0) (i l : Fin 4) :
    scaleAlgHom c (T_mat (X8 K) (Y8 K) i l) =
      C ((∏ m : Fin 4, c m) * (c i)⁻¹ * (c l)⁻¹) * T_mat (X8 K) (Y8 K) i l := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have hmap : scaleAlgHom c (T_mat (X8 K) (Y8 K) i l) =
      T_mat (fun m => C (c m) * X8 K m) (fun m => C (c m) * Y8 K m) i l := by
    unfold T_mat
    simp only [Matrix.of_apply]
    split_ifs
    · simp
    · simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [scaleAlgHom_X8, scaleAlgHom_Y8]
  rw [hmap]
  have h01 : (c 0 * c 1 * c 2 * c 3) * (c 0)⁻¹ * (c 1)⁻¹ = c 2 * c 3 := by field_simp
  have h02 : (c 0 * c 1 * c 2 * c 3) * (c 0)⁻¹ * (c 2)⁻¹ = c 1 * c 3 := by field_simp
  have h03 : (c 0 * c 1 * c 2 * c 3) * (c 0)⁻¹ * (c 3)⁻¹ = c 1 * c 2 := by field_simp
  have h10 : (c 0 * c 1 * c 2 * c 3) * (c 1)⁻¹ * (c 0)⁻¹ = c 2 * c 3 := by field_simp
  have h12 : (c 0 * c 1 * c 2 * c 3) * (c 1)⁻¹ * (c 2)⁻¹ = c 0 * c 3 := by field_simp
  have h13 : (c 0 * c 1 * c 2 * c 3) * (c 1)⁻¹ * (c 3)⁻¹ = c 0 * c 2 := by field_simp
  have h20 : (c 0 * c 1 * c 2 * c 3) * (c 2)⁻¹ * (c 0)⁻¹ = c 1 * c 3 := by field_simp
  have h21 : (c 0 * c 1 * c 2 * c 3) * (c 2)⁻¹ * (c 1)⁻¹ = c 0 * c 3 := by field_simp
  have h23 : (c 0 * c 1 * c 2 * c 3) * (c 2)⁻¹ * (c 3)⁻¹ = c 0 * c 1 := by field_simp
  have h30 : (c 0 * c 1 * c 2 * c 3) * (c 3)⁻¹ * (c 0)⁻¹ = c 1 * c 2 := by field_simp
  have h31 : (c 0 * c 1 * c 2 * c 3) * (c 3)⁻¹ * (c 1)⁻¹ = c 0 * c 2 := by field_simp
  have h32 : (c 0 * c 1 * c 2 * c 3) * (c 3)⁻¹ * (c 2)⁻¹ = c 0 * c 1 := by field_simp
  fin_cases i <;> fin_cases l <;>
    simp [T_mat, Fin.sum_univ_four, Fin.prod_univ_four,
      h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32, map_mul] <;>
    ring

noncomputable def Width5Factorization.scale {K : Type*} [Field K] {ℓ : LinearForm8 K}
    (F : Width5Factorization K ℓ) (c : Fin 4 → K) (hc : ∀ m, c m ≠ 0) :
    Width5Factorization K ⟨fun i => ℓ.α i * c i, fun j => ℓ.β j * c j⟩ where
  A i r :=
    (LinearForm8.mk (fun m => (F.A i r).α m * c m) (fun m => (F.A i r).β m * c m)).smul
      ((∏ m : Fin 4, c m)⁻¹ * c i)
  B r l :=
    (LinearForm8.mk (fun m => (F.B r l).α m * c m) (fun m => (F.B r l).β m * c m)).smul (c l)
  factor_mod_ell i l := by
    rcases F.factor_mod_ell i l with ⟨q, hq⟩
    set P : K := ∏ m : Fin 4, c m
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hc m
    refine ⟨C (P⁻¹ * c i * c l) * scaleAlgHom c q, ?_⟩
    have h := congrArg (fun p => C (P⁻¹ * c i * c l) * scaleAlgHom c p) hq
    rw [map_sub, map_sum, T_mat_scale_poly c hc, mul_sub, Finset.mul_sum,
        map_mul (scaleAlgHom c), scaleAlgHom_toPoly] at h
    have h1 : C (P⁻¹ * c i * c l) * (C (P * (c i)⁻¹ * (c l)⁻¹) * T_mat (X8 K) (Y8 K) i l) =
        T_mat (X8 K) (Y8 K) i l := by
      rw [← mul_assoc, ← map_mul]
      have hci := hc i; have hcl := hc l
      have : (P⁻¹ * c i * c l) * (P * (c i)⁻¹ * (c l)⁻¹) = 1 := by field_simp
      rw [this, map_one, one_mul]
    rw [h1] at h
    have hsum : (∑ r : Fin 5,
        C (P⁻¹ * c i * c l) * scaleAlgHom c ((F.A i r).toPoly * (F.B r l).toPoly)) =
      ∑ r : Fin 5,
        ((LinearForm8.mk (fun m => (F.A i r).α m * c m) (fun m => (F.A i r).β m * c m)).smul
          (P⁻¹ * c i)).toPoly *
        ((LinearForm8.mk (fun m => (F.B r l).α m * c m) (fun m => (F.B r l).β m * c m)).smul
          (c l)).toPoly := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul (scaleAlgHom c), scaleAlgHom_toPoly, scaleAlgHom_toPoly,
          LinearForm8.smul_toPoly, LinearForm8.smul_toPoly, map_mul, map_mul]
      ring
    rw [hsum] at h
    rw [h]; ring

theorem pureX_reduce_to_normal_form {K : Type*} [Field K]
    (ℓ : LinearForm8 K) (hβ : ℓ.β = 0)
    (h2coeff : ∃ i j : Fin 4, i ≠ j ∧ ℓ.α i ≠ 0 ∧ ℓ.α j ≠ 0)
    (F : Width5Factorization K ℓ) :
    Nonempty (Width5Factorization K ⟨![1, 1, 0, 0], 0⟩) ∨
    Nonempty (Width5Factorization K ⟨![1, 1, 1, 0], 0⟩) ∨
    Nonempty (Width5Factorization K ⟨![1, 1, 1, 1], 0⟩) := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter fun i => ℓ.α i ≠ 0
  have hScard_ge : 2 ≤ S.card := by
    rcases h2coeff with ⟨i, j, hij, hi, hj⟩
    have hsub : ({i, j} : Finset (Fin 4)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [S, hi, hj]
    calc 2 = ({i, j} : Finset (Fin 4)).card := by rw [Finset.card_pair hij]
         _ ≤ S.card := Finset.card_le_card hsub
  have hScard_le : S.card ≤ 4 := le_trans (Finset.card_le_univ S) (by simp)
  let k := S.card
  let T : Finset (Fin 4) := Finset.univ.filter fun i => i.val < k
  have hTcard : T.card = k := by
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with hk | hk | hk <;> simp [T, hk] <;> decide
  have hcard_eq : T.card = S.card := hTcard
  have hcomp_eq : Tᶜ.card = Sᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_eq]
  let e1 : {x // x ∈ T} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hcard_eq])
  let e2 : {x // x ∉ T} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    have h1 : Fintype.card {x // x ∉ T} = Tᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Finset.mem_compl.symm)
    have h2 : Fintype.card {x // x ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Finset.mem_compl.symm)
    rw [h1, h2, hcomp_eq])
  let σ : Equiv.Perm (Fin 4) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans <|
    (Equiv.sumCongr e1 e2).trans <|
    (Equiv.sumCompl (· ∈ S))
  have hσ_mem : ∀ i : Fin 4, ℓ.α (σ i) ≠ 0 ↔ i.val < k := by
    intro i
    have hmem : σ i ∈ S ↔ i ∈ T := by
      by_cases hi : i ∈ T
      · have : σ i = (e1 ⟨i, hi⟩).val := by simp [σ, hi]
        rw [this]
        exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).property⟩
      · have : σ i = (e2 ⟨i, hi⟩).val := by simp [σ, hi]
        rw [this]
        have hnotS : (e2 ⟨i, hi⟩).val ∉ S := (e2 ⟨i, hi⟩).property
        exact ⟨fun h => absurd h hnotS, fun h => absurd h hi⟩
    simpa [S, T] using hmem
  let F1 := F.perm σ
  let c : Fin 4 → K := fun i => if h : ℓ.α (σ i) ≠ 0 then (ℓ.α (σ i))⁻¹ else 1
  have hc : ∀ i, c i ≠ 0 := fun i => by
    by_cases h : ℓ.α (σ i) = 0 <;> simp [c, h]
  let F2 := F1.scale c hc
  have hℓ2_β : (fun j : Fin 4 => (ℓ.β ∘ σ) j * c j) = 0 := by
    ext j; simp [hβ]
  have hℓ2_α : ∀ i : Fin 4, (ℓ.α ∘ σ) i * c i = if i.val < k then 1 else 0 := by
    intro i
    simp only [Function.comp_apply, c]
    by_cases h : i.val < k
    · have hne : ℓ.α (σ i) ≠ 0 := (hσ_mem i).mpr h
      simp [h, hne]
    · have heq : ℓ.α (σ i) = 0 := not_not.mp (mt (hσ_mem i).mp h)
      simp [h, heq]
  have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with hk | hk | hk
  · left
    have hEq : LinearForm8.mk (fun i => (ℓ.α ∘ σ) i * c i) (fun j => (ℓ.β ∘ σ) j * c j) =
        ⟨![1, 1, 0, 0], 0⟩ := by
      rw [hℓ2_β]
      congr 1; ext i; rw [hℓ2_α i, hk]; fin_cases i <;> rfl
    exact ⟨hEq ▸ F2⟩
  · right; left
    have hEq : LinearForm8.mk (fun i => (ℓ.α ∘ σ) i * c i) (fun j => (ℓ.β ∘ σ) j * c j) =
        ⟨![1, 1, 1, 0], 0⟩ := by
      rw [hℓ2_β]
      congr 1; ext i; rw [hℓ2_α i, hk]; fin_cases i <;> rfl
    exact ⟨hEq ▸ F2⟩
  · right; right
    have hEq : LinearForm8.mk (fun i => (ℓ.α ∘ σ) i * c i) (fun j => (ℓ.β ∘ σ) j * c j) =
        ⟨![1, 1, 1, 1], 0⟩ := by
      rw [hℓ2_β]
      congr 1; ext i; rw [hℓ2_α i, hk]; fin_cases i <;> rfl
    exact ⟨hEq ▸ F2⟩

end

end Perm4TheoremC
