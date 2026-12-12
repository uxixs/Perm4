import Perm4.S3.Prop45.Basic

/-!
# Proposition 4.5, Steps 1 and 2: a constant kernel vector

If `v` is a nonzero constant vector (Step 1), a constant change of basis puts it in the
last coordinate and the configuration collapses to width 4 with a left kernel (excluded
by Proposition 4.4) or to width 3.  If `v = ℓ • c` with `c` constant (Step 2), the common
factor cancels and Step 1 applies.
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

lemma C_vec_ne_zero {n : ℕ} {c : Fin n → K} (h : (fun i => (C (c i) : P6 K)) ≠ 0) : c ≠ 0 := by
  rintro rfl; apply h; funext i; simp

lemma dot_C_C {n : ℕ} (e c : Fin n → K) :
    (fun i => (C (e i) : P6 K)) ⬝ᵥ (fun i => C (c i)) = C (e ⬝ᵥ c) := by
  simp [dotProduct, map_sum]

/-- Step 1, `w` linear. -/
theorem step1_lin (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {w : Fin 5 → P6 K} (c : Fin 5 → K)
    (P : Prob A B (fun i => C (c i)) w) (hw1 : HomVec 1 w) : False := by
  have hc : c ≠ 0 := C_vec_ne_zero P.hv
  obtain ⟨G, hG, hcol⟩ := exists_col_basis c hc 4
  obtain ⟨hGH, hHG⟩ := exists_inv_pair G hG
  have P' := P.xf G G⁻¹ hGH hHG
  have hlast : ∀ i, (A * G.map (C : K → P6 K)) i (Fin.last 4) = 0 := by
    intro i
    have := congrFun P.hAv i
    simpa [Matrix.mul_apply, mulVec, dotProduct, hcol] using this
  have hwlast : (w ᵥ* G.map (C : K → P6 K)) (Fin.last 4) = 0 := by
    have := P.hvw
    simpa [vecMul, dotProduct, hcol] using this
  obtain ⟨A₄, B₄, w₄, hAB₄, hA₄, hB₄, hw₄, hw₄ne, hw₄B⟩ :=
    GapB.R1.extract_width4_after_last_col_zero (A * G.map (C : K → P6 K)) (G⁻¹.map (C : K → P6 K) * B)
      (w ᵥ* G.map (C : K → P6 K)) P'.lin.hA P'.lin.hB (xf_homCovec G hw1) P'.hw P'.lin.hAB hlast hwlast
      P'.hwB
  exact Perm4S2.prop44_part2_no_width4_deg1_left_ker_P6 h2 A₄ B₄ w₄ hA₄ hB₄ hw₄ hw₄ne hAB₄
    hw₄B

/-- Step 1, both kernel vectors constant. -/
theorem step1_const {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} (c e : Fin 5 → K)
    (P : Prob A B (fun i => C (c i)) (fun i => C (e i))) : False := by
  have hc : c ≠ 0 := C_vec_ne_zero P.hv
  have he : e ≠ 0 := C_vec_ne_zero P.hw
  have hec : e ⬝ᵥ c = 0 := by
    have := P.hvw
    rw [dot_C_C] at this
    exact (MvPolynomial.C_eq_zero).mp this
  obtain ⟨G, H, hGH, hHG, hcol, hrow⟩ := exists_basis_dual c e hc he hec
  have P' := P.xf G H hGH hHG
  have hlast : ∀ i, (A * G.map (C : K → P6 K)) i (Fin.last 4) = 0 := by
    intro i
    have := congrFun P.hAv i
    simpa [Matrix.mul_apply, mulVec, dotProduct, hcol] using this
  have hw' : (fun i => (C (e i) : P6 K)) ᵥ* G.map (C : K → P6 K) = fun j => C ((Pi.single 3 1 : Fin 5 → K) j) := by
    rw [← hrow]
    funext j
    simp [vecMul, dotProduct, map_sum]
  have hrow3 : ∀ j, (H.map (C : K → P6 K) * B) (Fin.castSucc (Fin.last 3)) j = 0 := by
    intro j
    have := congrFun P'.hwB j
    rw [hw'] at this
    simpa [vecMul, dotProduct, Pi.single_apply] using this
  obtain ⟨A₃, B₃, hAB₃, hA₃, hB₃⟩ :=
    GapB.R1.extract_width3_after_two_zero_coordinates (A * G.map (C : K → P6 K)) (H.map (C : K → P6 K) * B)
      P'.lin.hA P'.lin.hB P'.lin.hAB hlast hrow3
  exact Perm4S2.no_width3_TMat_P6 A₃ B₃ hA₃ hB₃ hAB₃

/-- Step 1: a nonzero constant right kernel vector is impossible. -/
theorem step1 (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {w : Fin 5 → P6 K} (c : Fin 5 → K)
    (P : Prob A B (fun i => C (c i)) w)
    (hw : HomVec 1 w ∨ ∃ e : Fin 5 → K, w = fun i => C (e i)) : False := by
  rcases hw with hw | ⟨e, rfl⟩
  · exact step1_lin h2 c P hw
  · exact step1_const c e P

/-- Step 1 transposed: a nonzero constant left kernel vector is impossible. -/
theorem step1' (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v : Fin 5 → P6 K} (e : Fin 5 → K)
    (P : Prob A B v (fun i => C (e i)))
    (hv : HomVec 1 v ∨ ∃ c : Fin 5 → K, v = fun i => C (c i)) : False :=
  step1 h2 e P.transpose hv

/-- Step 2: a kernel vector `ℓ • c` with `c` constant is impossible. -/
theorem step2 (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {w : Fin 5 → P6 K} (ℓ : P6 K) (c : Fin 5 → K)
    (P : Prob A B (fun i => ℓ * C (c i)) w)
    (hw : HomVec 1 w ∨ ∃ e : Fin 5 → K, w = fun i => C (e i)) : False := by
  have hℓ : ℓ ≠ 0 := by
    rintro rfl; apply P.hv; funext i; simp
  have hc : (fun i => (C (c i) : P6 K)) ≠ 0 := by
    intro h; apply P.hv; funext i
    have := congrFun h i
    simp only [Pi.zero_apply] at this ⊢
    rw [this, mul_zero]
  have hAc := GapB.R2.cancel_common_factor_matrix_kernel A ℓ c hℓ P.hAv
  have hpair := GapB.R2.cancel_common_factor_pairing ℓ c w hℓ
    (by rw [dotProduct_comm]; exact P.hvw)
  exact step1 h2 c ⟨P.lin, hAc, P.hwB, by rw [dotProduct_comm]; exact hpair, hc, P.hw⟩ hw

end

end Perm4.S3.Prop45
