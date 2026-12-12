import Perm4.S2.Prop44_Part2
import Perm4.S3.R1
import Perm4.S3.R2
import Perm4.S3.Case33I

/-!
# Proposition 4.5: basic toolkit

Shared definitions for the proof that the orthogonal-kernel width-5 configuration
on `S = {x₁ = x₂ = 0}` is impossible.
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

/-- The restricted target matrix `T|S`. -/
abbrev TT : Matrix (Fin 4) (Fin 4) (P6 K) := TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4

/-- The kernel vector `κ = (0, 0, x₃, -x₄)` of `T`. -/
abbrev kap : Fin 4 → P6 K := kappaHomog (X3 (K := K)) X4

/-- All entries of `v` are homogeneous of degree `d`. -/
def HomVec {n : ℕ} (d : ℕ) (v : Fin n → P6 K) : Prop := ∀ i, (v i).IsHomogeneous d

/-- `A`, `B` are linear and `A * B = T`. -/
structure LinFact (A : Matrix (Fin 4) (Fin 5) (P6 K)) (B : Matrix (Fin 5) (Fin 4) (P6 K)) :
    Prop where
  hA : ∀ i j, (A i j).IsHomogeneous 1
  hB : ∀ i j, (B i j).IsHomogeneous 1
  hAB : A * B = TT

lemma TT_transpose : (TT (K := K))ᵀ = TT := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma TT00 : (TT (K := K)) 0 0 = 0 := rfl
lemma TT01 : (TT (K := K)) 0 1 = qPoly := rfl
lemma TT10 : (TT (K := K)) 1 0 = qPoly := rfl
lemma TT11 : (TT (K := K)) 1 1 = 0 := rfl
lemma TT02 : (TT (K := K)) 0 2 = Y2 * X4 := rfl
lemma TT12 : (TT (K := K)) 1 2 = Y1 * X4 := rfl
lemma TT20 : (TT (K := K)) 2 0 = Y2 * X4 := rfl
lemma TT21 : (TT (K := K)) 2 1 = Y1 * X4 := rfl
lemma TT22 : (TT (K := K)) 2 2 = 0 := rfl

lemma TT_mulVec_kap : (TT (K := K)) *ᵥ kap = 0 := TMat_mulVec_kappaHomog _ _ _ _ _ _

lemma kap_vecMul_TT : (kap (K := K)) ᵥ* TT = 0 := by
  rw [← mulVec_transpose, TT_transpose, TT_mulVec_kap]

lemma two_ne_zero_P6 (h2 : (2 : K) ≠ 0) : (2 : P6 K) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.constantCoeff) h
  rw [map_ofNat, map_zero] at this
  exact h2 this

lemma TT_inj (h2 : (2 : K) ≠ 0) (u : Fin 4 → P6 K) (hu : TT *ᵥ u = 0) (h3 : u 3 = 0) :
    u = 0 := by
  obtain ⟨h0, h1, h23⟩ := ker_T_coords (R := P6 K) (two_ne_zero_P6 h2)
    (Or.inl X3_ne_zero) Y1_ne_zero Y2_ne_zero (qPoly_ne_zero (K := K)) u hu
  rw [h3, mul_zero, add_zero] at h23
  have hu2 : u 2 = 0 := (mul_eq_zero.mp h23).resolve_left X4_ne_zero
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact hu2
  · exact h3

/-- Determinant trick over the domain `P6 K`: a nonzero left kernel vector forces a
nonzero right kernel vector. -/
lemma exists_mulVec_of_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) (P6 K))
    (y : Fin n → P6 K) (hy : y ≠ 0) (hyM : y ᵥ* M = 0) : ∃ α ≠ 0, M *ᵥ α = 0 :=
  exists_mulVec_eq_zero_iff.mpr (exists_vecMul_eq_zero_iff.mp ⟨y, hy, hyM⟩)

/-! ### Homogeneity helpers -/

lemma homog_mul_C {p : P6 K} {d : ℕ} (hp : p.IsHomogeneous d) (c : K) :
    (p * C c).IsHomogeneous d := by
  rw [mul_comm]; exact hp.C_mul c

lemma homog_sum {n d : ℕ} {f : Fin n → P6 K} (h : ∀ k, (f k).IsHomogeneous d) :
    (∑ k, f k).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ (fun k _ => h k)

/-! ### Constant change of basis -/

section Basis

variable (G H : Matrix (Fin 5) (Fin 5) K)

lemma map_mul_map_C (hGH : G * H = 1) :
    G.map (C : K → P6 K) * H.map (C : K → P6 K) = 1 := by
  rw [← Matrix.map_mul (f := (C : K →+* P6 K)), hGH]
  exact Matrix.map_one _ (map_zero _) (map_one _)

variable {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}

lemma LinFact.xf (hF : LinFact A B) (hGH : G * H = 1) :
    LinFact (A * G.map (C : K → P6 K)) (H.map (C : K → P6 K) * B) where
  hA i j := by
    rw [Matrix.mul_apply]
    exact homog_sum fun k => homog_mul_C (hF.hA i k) (G k j)
  hB i j := by
    rw [Matrix.mul_apply]
    exact homog_sum fun k => (hF.hB k j).C_mul (H i k)
  hAB := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G.map (C : K → P6 K)), map_mul_map_C G H hGH,
      Matrix.one_mul, hF.hAB]

lemma xf_mulVec (hGH : G * H = 1) (v : Fin 5 → P6 K) :
    (A * G.map (C : K → P6 K)) *ᵥ (H.map (C : K → P6 K) *ᵥ v) = A *ᵥ v := by
  rw [mulVec_mulVec, Matrix.mul_assoc, map_mul_map_C G H hGH, Matrix.mul_one]

lemma xf_vecMul (hGH : G * H = 1) (w : Fin 5 → P6 K) :
    (w ᵥ* G.map (C : K → P6 K)) ᵥ* (H.map (C : K → P6 K) * B) = w ᵥ* B := by
  rw [vecMul_vecMul, ← Matrix.mul_assoc, map_mul_map_C G H hGH, Matrix.one_mul]

lemma xf_dot (hGH : G * H = 1) (v w : Fin 5 → P6 K) :
    (w ᵥ* G.map (C : K → P6 K)) ⬝ᵥ (H.map (C : K → P6 K) *ᵥ v) = w ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_vecMul, map_mul_map_C G H hGH, vecMul_one]

lemma xf_vec_ne (hGH : G * H = 1) {v : Fin 5 → P6 K} (hv : v ≠ 0) :
    H.map (C : K → P6 K) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun x => G.map (C : K → P6 K) *ᵥ x) h
  simpa [mulVec_mulVec, map_mul_map_C G H hGH] using this

lemma xf_covec_ne (hHG : H * G = 1) {w : Fin 5 → P6 K} (hw : w ≠ 0) :
    w ᵥ* G.map (C : K → P6 K) ≠ 0 := by
  intro h
  apply hw
  have := congrArg (fun x => x ᵥ* H.map (C : K → P6 K)) h
  simpa [vecMul_vecMul, map_mul_map_C G H ((mul_eq_one_comm_of_card_eq (Fin 5) (Fin 5) K rfl).mp hHG)] using this

lemma xf_homVec {d : ℕ} {v : Fin 5 → P6 K} (hv : HomVec d v) : HomVec d (H.map (C : K → P6 K) *ᵥ v) := by
  intro i
  simp only [mulVec, dotProduct, Matrix.map_apply]
  exact homog_sum fun k => (hv k).C_mul (H i k)

lemma xf_homCovec {d : ℕ} {w : Fin 5 → P6 K} (hw : HomVec d w) :
    HomVec d (w ᵥ* G.map (C : K → P6 K)) := by
  intro j
  simp only [vecMul, dotProduct, Matrix.map_apply]
  exact homog_sum fun k => homog_mul_C (hw k) (G k j)

end Basis

/-! ### Transposition symmetry -/

lemma LinFact.transpose {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    (hF : LinFact A B) : LinFact Bᵀ Aᵀ where
  hA i j := hF.hB j i
  hB i j := hF.hA j i
  hAB := by rw [← Matrix.transpose_mul, hF.hAB, TT_transpose]

/-! ### Existence of constant bases -/

lemma sign_cast_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma det_updateCol_one {n : ℕ} (i : Fin n) (b : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol i b).det = b i := by
  rw [← cramer_apply, cramer_one]; rfl

/-- A nonzero constant vector is a column of an invertible constant matrix. -/
lemma exists_col_basis {n : ℕ} (b : Fin n → K) (hb : b ≠ 0) (j0 : Fin n) :
    ∃ G : Matrix (Fin n) (Fin n) K, G.det ≠ 0 ∧ ∀ r, G r j0 = b r := by
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h; push_neg at h; exact hb (funext h)
  refine ⟨((1 : Matrix (Fin n) (Fin n) K).updateCol i b).submatrix id (Equiv.swap i j0),
    ?_, ?_⟩
  · rw [det_permute', det_updateCol_one]
    exact mul_ne_zero (sign_cast_ne_zero _) hi
  · intro r
    simp [Equiv.swap_apply_right]

/-- Inverse pair from a nonzero determinant. -/
lemma exists_inv_pair {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (hG : G.det ≠ 0) :
    G * G⁻¹ = 1 ∧ G⁻¹ * G = 1 :=
  ⟨mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG), nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)⟩

/-- Two independent constant vectors are columns `3` and `4` of an invertible matrix. -/
lemma exists_basis_two (a b : Fin 5 → K)
    (hind : ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    ∃ G H : Matrix (Fin 5) (Fin 5) K, G * H = 1 ∧ H * G = 1 ∧
      (∀ r, G r 3 = a r) ∧ (∀ r, G r 4 = b r) := by
  have hb : b ≠ 0 := by
    intro h
    have := hind 0 1 (by simp [h])
    simp at this
  obtain ⟨G1, hG1, hcol⟩ := exists_col_basis b hb 4
  obtain ⟨h11, h12⟩ := exists_inv_pair G1 hG1
  set a' := G1⁻¹ *ᵥ a with ha'def
  have haG : G1 *ᵥ a' = a := by rw [ha'def, mulVec_mulVec, h11, one_mulVec]
  obtain ⟨k, hk4, hk⟩ : ∃ k : Fin 5, k ≠ 4 ∧ a' k ≠ 0 := by
    by_contra h
    push_neg at h
    have hsingle : a' = Pi.single 4 (a' 4) := by
      funext j
      by_cases hj : j = 4
      · subst hj; simp
      · simp [Pi.single_apply, hj, h j hj]
    have haeq : a = (a' 4) • b := by
      rw [← haG, hsingle]
      funext r
      simp [mulVec, dotProduct, Pi.single_apply, hcol, mul_comm]
    have := hind 1 (-(a' 4)) (by rw [haeq]; funext r; simp)
    simp at this
  set G2 := ((1 : Matrix (Fin 5) (Fin 5) K).updateCol k a').submatrix id (Equiv.swap k 3)
    with hG2def
  have hG2det : G2.det ≠ 0 := by
    rw [hG2def, det_permute', det_updateCol_one]
    exact mul_ne_zero (sign_cast_ne_zero _) hk
  obtain ⟨h21, h22⟩ := exists_inv_pair G2 hG2det
  have hG2_3 : ∀ r, G2 r 3 = a' r := by
    intro r; simp [hG2def, Equiv.swap_apply_right]
  have hG2_4 : ∀ r, G2 r 4 = (1 : Matrix (Fin 5) (Fin 5) K) r 4 := by
    intro r
    have h4 : Equiv.swap k 3 4 = 4 :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hk4) (by decide)
    simp only [hG2def, submatrix_apply, id, h4]
    rw [updateCol_ne (Ne.symm hk4)]
  refine ⟨G1 * G2, G2⁻¹ * G1⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G2, h21, Matrix.one_mul, h11]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G1⁻¹, h12, Matrix.one_mul, h22]
  · intro r
    rw [Matrix.mul_apply]
    simp only [hG2_3]
    rw [← haG]; rfl
  · intro r
    rw [Matrix.mul_apply]
    simp only [hG2_4]
    simp [Matrix.one_apply, hcol]

/-- A constant vector `b` and a constant covector `e` with `e · b = 0` can be normalised
simultaneously: `G e₄ = b` and `eᵀ G = e₃ᵀ`. -/
lemma exists_basis_dual (b e : Fin 5 → K) (hb : b ≠ 0) (he : e ≠ 0) (heb : e ⬝ᵥ b = 0) :
    ∃ G H : Matrix (Fin 5) (Fin 5) K, G * H = 1 ∧ H * G = 1 ∧
      (∀ r, G r 4 = b r) ∧ e ᵥ* G = Pi.single 3 1 := by
  obtain ⟨G1, hG1, hcol⟩ := exists_col_basis b hb 4
  obtain ⟨h11, h12⟩ := exists_inv_pair G1 hG1
  set e' := e ᵥ* G1 with he'def
  have he'4 : e' 4 = 0 := by
    rw [he'def, ← heb]; simp [vecMul, dotProduct, hcol]
  have he'ne : e' ≠ 0 := by
    intro h
    apply he
    have : e' ᵥ* G1⁻¹ = e := by rw [he'def, vecMul_vecMul, h11, vecMul_one]
    rw [← this, h, zero_vecMul]
  obtain ⟨k, hk⟩ : ∃ k, e' k ≠ 0 := by
    by_contra h; push_neg at h; exact he'ne (funext h)
  have hk4 : k ≠ 4 := by rintro rfl; exact hk he'4
  set M := ((1 : Matrix (Fin 5) (Fin 5) K).updateRow k e').submatrix (Equiv.swap k 3) id
    with hMdef
  have hMdet : M.det ≠ 0 := by
    have hT1 : (1 : Matrix (Fin 5) (Fin 5) K).updateRow k e' =
        ((1 : Matrix (Fin 5) (Fin 5) K).updateCol k e')ᵀ := by
      rw [← updateRow_transpose, transpose_one]
    rw [hMdef, det_permute, hT1, det_transpose, det_updateCol_one]
    exact mul_ne_zero (sign_cast_ne_zero _) hk
  obtain ⟨hM1, hM2⟩ := exists_inv_pair M hMdet
  have hMrow : ∀ j, M 3 j = e' j := by
    intro j; simp [hMdef, Equiv.swap_apply_right]
  have hMcol : ∀ r, M r 4 = (1 : Matrix (Fin 5) (Fin 5) K) r 4 := by
    intro r
    simp only [hMdef, submatrix_apply, id]
    by_cases hr : Equiv.swap k 3 r = k
    · rw [hr, updateRow_self, he'4]
      have : r = 3 := by
        have := congrArg (Equiv.swap k 3) hr
        simpa [Equiv.swap_apply_left] using this
      subst this; rfl
    · rw [updateRow_ne hr]
      by_cases hr4 : r = 4
      · subst hr4
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk4) (by decide)]
      · have : Equiv.swap k 3 r ≠ 4 := by
          intro h
          apply hr4
          have := congrArg (Equiv.swap k 3) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (Ne.symm hk4) (by decide)]
            at this
          exact this
        simp [Matrix.one_apply, this, hr4]
  -- `M⁻¹ e₄ = e₄`
  have hMinv4 : ∀ r, M⁻¹ r 4 = (1 : Matrix (Fin 5) (Fin 5) K) r 4 := by
    intro r
    have hMe : M *ᵥ Pi.single 4 1 = Pi.single 4 1 := by
      funext s; simp [mulVec, dotProduct, Pi.single_apply, hMcol, Matrix.one_apply]
    have : M⁻¹ *ᵥ Pi.single 4 1 = (Pi.single 4 1 : Fin 5 → K) := by
      conv_lhs => rw [← hMe]
      rw [mulVec_mulVec, hM2, one_mulVec]
    have := congrFun this r
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have hrow3 : (Pi.single 3 1 : Fin 5 → K) ᵥ* M = e' := by
    funext j; simp [vecMul, dotProduct, Pi.single_apply, hMrow]
  refine ⟨G1 * M⁻¹, M * G1⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M⁻¹, hM2, Matrix.one_mul, h11]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G1⁻¹, h12, Matrix.one_mul, hM1]
  · intro r
    rw [Matrix.mul_apply]
    simp only [hMinv4]
    simp [Matrix.one_apply, hcol]
  · rw [← vecMul_vecMul, ← he'def, ← hrow3, vecMul_vecMul, hM1, vecMul_one]

/-! ### The full configuration -/

/-- The orthogonal-kernel configuration of Proposition 4.5 (degree data kept separately). -/
structure Prob (A : Matrix (Fin 4) (Fin 5) (P6 K)) (B : Matrix (Fin 5) (Fin 4) (P6 K))
    (v w : Fin 5 → P6 K) : Prop where
  lin : LinFact A B
  hAv : A *ᵥ v = 0
  hwB : w ᵥ* B = 0
  hvw : w ⬝ᵥ v = 0
  hv : v ≠ 0
  hw : w ≠ 0

lemma Prob.transpose {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (P : Prob A B v w) : Prob Bᵀ Aᵀ w v where
  lin := P.lin.transpose
  hAv := by rw [mulVec_transpose, P.hwB]
  hwB := by rw [vecMul_transpose, P.hAv]
  hvw := by rw [dotProduct_comm, P.hvw]
  hv := P.hw
  hw := P.hv

lemma Prob.xf {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (P : Prob A B v w) (G H : Matrix (Fin 5) (Fin 5) K)
    (hGH : G * H = 1) (hHG : H * G = 1) :
    Prob (A * G.map (C : K → P6 K)) (H.map (C : K → P6 K) * B) (H.map (C : K → P6 K) *ᵥ v) (w ᵥ* G.map (C : K → P6 K)) where
  lin := P.lin.xf G H hGH
  hAv := by rw [xf_mulVec G H hGH, P.hAv]
  hwB := by rw [xf_vecMul G H hGH, P.hwB]
  hvw := by rw [xf_dot G H hGH, P.hvw]
  hv := xf_vec_ne G H hGH P.hv
  hw := xf_covec_ne G H hHG P.hw

end

end Perm4.S3.Prop45
