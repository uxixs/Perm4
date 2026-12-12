import Perm4.S3.Prop45.Step4b

/-!
# Proposition 4.5, Step 4 (part c): shifting to `Bκ = 0`, `κᵀA = 0`, then the normal form
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

lemma mul_vecMulVec_eq {A : Matrix (Fin 4) (Fin 5) (P6 K)} (v : Fin 5 → P6 K) (y : Fin 4 → P6 K) :
    A * vecMulVec v y = vecMulVec (A *ᵥ v) y := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma vecMulVec_mulVec_eq (x : Fin 4 → P6 K) (w v : Fin 5 → P6 K) :
    vecMulVec x w *ᵥ v = (w ⬝ᵥ v) • x := by
  funext i
  simp [vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

lemma vecMul_vecMulVec_eq (w v : Fin 5 → P6 K) (y : Fin 4 → P6 K) :
    w ᵥ* vecMulVec v y = (w ⬝ᵥ v) • y := by
  funext j
  simp [vecMulVec_apply, vecMul, dotProduct, Finset.sum_mul, mul_assoc]

/-- Shifting `A ← A - δ wᵀ`, `B ← B - v γᵀ` with constant `δ, γ` keeps the configuration. -/
theorem Prob.shift {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (P : Prob A B v w) (hv1 : HomVec 1 v) (hw1 : HomVec 1 w)
    (δ γ : Fin 4 → K) :
    Prob (A - vecMulVec (fun i => C (δ i)) w) (B - vecMulVec v (fun j => C (γ j))) v w := by
  have hwB' : w ᵥ* (B - vecMulVec v (fun j => C (γ j))) = 0 := by
    rw [Matrix.vecMul_sub, vecMul_vecMulVec_eq, P.hwB, P.hvw, zero_smul, sub_zero]
  refine ⟨⟨fun i j => ?_, fun i j => ?_, ?_⟩, ?_, hwB', P.hvw, P.hv, P.hw⟩
  · simp only [Matrix.sub_apply, vecMulVec_apply]
    exact (P.lin.hA i j).sub ((hw1 j).C_mul _)
  · simp only [Matrix.sub_apply, vecMulVec_apply]
    exact (P.lin.hB i j).sub (homog_mul_C (hv1 i) _)
  · rw [Matrix.sub_mul, vecMulVec_mul_eq, hwB', Matrix.mul_sub, mul_vecMulVec_eq, P.hAv,
      P.lin.hAB]
    ext i j
    simp [vecMulVec_apply]
  · rw [Matrix.sub_mulVec, vecMulVec_mulVec_eq, P.hAv, P.hvw, zero_smul, sub_zero]

/-- From `Bκ = 0` and `κᵀA = 0`, a constant change of basis reaches the normal form. -/
theorem nf_of_kap {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (P : Prob A B v w) (hv1 : HomVec 1 v) (hw1 : HomVec 1 w)
    (hBk : B *ᵥ kap = 0) (hkA : kap ᵥ* A = 0) :
    ∃ G H : Matrix (Fin 5) (Fin 5) K, G * H = 1 ∧ H * G = 1 ∧
      NF (A * G.map (C : K → P6 K)) (H.map (C : K → P6 K) * B) (H.map (C : K → P6 K) *ᵥ v) (w ᵥ* G.map (C : K → P6 K)) := by
  have hd : ∀ k, ∃ d : K, B k 2 = C d * X4 ∧ B k 3 = C d * X3 := by
    intro k
    have hk := congrFun hBk k
    simp [kappaHomog, mulVec, dotProduct, Fin.sum_univ_four] at hk
    have := X3_mul_eq_X4_mul (Perm4S2.linFormOfHomog1 (B k 2))
      (Perm4S2.linFormOfHomog1 (B k 3))
      (by rw [Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hB k 2),
            Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hB k 3)]; linear_combination hk)
    rwa [Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hB k 2),
      Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hB k 3)] at this
  have he : ∀ j, ∃ e : K, A 2 j = C e * X4 ∧ A 3 j = C e * X3 := by
    intro j
    have hj := congrFun hkA j
    simp [kappaHomog, vecMul, dotProduct, Fin.sum_univ_four] at hj
    have := X3_mul_eq_X4_mul (Perm4S2.linFormOfHomog1 (A 2 j))
      (Perm4S2.linFormOfHomog1 (A 3 j))
      (by rw [Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hA 2 j),
            Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hA 3 j)]; linear_combination hj)
    rwa [Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hA 2 j),
      Perm4S2.linFormOfHomog1_toPoly _ (P.lin.hA 3 j)] at this
  choose d hd2 hd3 using hd
  choose e he2 he3 using he
  have hT : ∀ i j, TT i j = ∑ k, A i k * B k j := fun i j => by
    rw [← P.lin.hAB, Matrix.mul_apply]
  have hX4 : (X4 : P6 K) ≠ 0 := X4_ne_zero
  -- `e · d = 0`
  have hed : e ⬝ᵥ d = 0 := by
    have h22 := hT 2 2
    rw [TT22] at h22
    simp only [he2, hd2] at h22
    have : C (e ⬝ᵥ d) * (X4 * X4) = (0 : P6 K) := by
      rw [h22]
      simp only [dotProduct, map_sum, map_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    rcases mul_eq_zero.mp this with h | h
    · exact (MvPolynomial.C_eq_zero).mp h
    · exact absurd h (mul_ne_zero hX4 hX4)
  -- `eᵀ B = (y₂, y₁, ·, ·)` and `A d = (y₂, y₁, ·, ·)`
  have heB : ∀ (j : Fin 4) (Y : P6 K), TT 2 j = Y * X4 → ∑ k, C (e k) * B k j = Y := by
    intro j Y hY
    have hj := hT 2 j
    simp only [he2] at hj
    have : X4 * (∑ k, C (e k) * B k j) = X4 * Y := by
      rw [Finset.mul_sum, mul_comm X4 Y, ← hY, hj]
      apply Finset.sum_congr rfl; intro k _; ring
    exact mul_left_cancel₀ hX4 this
  have hAd : ∀ (i : Fin 4) (Y : P6 K), TT i 2 = Y * X4 → ∑ k, A i k * C (d k) = Y := by
    intro i Y hY
    have hi := hT i 2
    simp only [hd2] at hi
    have : X4 * (∑ k, A i k * C (d k)) = X4 * Y := by
      rw [Finset.mul_sum, mul_comm X4 Y, ← hY, hi]
      apply Finset.sum_congr rfl; intro k _; ring
    exact mul_left_cancel₀ hX4 this
  have heB0 := heB 0 Y2 TT20
  have heB1 := heB 1 Y1 TT21
  have hAd0 := hAd 0 Y2 TT02
  have hAd1 := hAd 1 Y1 TT12
  have hd0 : d ≠ 0 := by
    intro h0
    have := hAd0
    simp [h0] at this
    exact Y2_ne_zero this.symm
  have he0 : e ≠ 0 := by
    intro h0
    have := heB0
    simp [h0] at this
    exact Y2_ne_zero this.symm
  obtain ⟨G, H, hGH, hHG, hcol, hrow⟩ := exists_basis_dual d e hd0 he0 hed
  have hHrow : ∀ k, H 3 k = e k := by
    intro k
    have : (Pi.single 3 1 : Fin 5 → K) ᵥ* H = e := by
      rw [← hrow, vecMul_vecMul, hGH, vecMul_one]
    have := congrFun this k
    simpa [vecMul, dotProduct, Pi.single_apply] using this
  refine ⟨G, H, hGH, hHG, ⟨P.xf G H hGH hHG, xf_homVec H hv1, xf_homCovec G hw1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · -- `v'₃ = 0`
    have h2 := congrFun P.hAv 2
    simp only [mulVec, dotProduct, he2, Pi.zero_apply] at h2
    have : X4 * ∑ k, C (e k) * v k = 0 := by
      rw [Finset.mul_sum, ← h2]; apply Finset.sum_congr rfl; intro k _; ring
    have := (mul_eq_zero.mp this).resolve_left hX4
    simpa [mulVec, dotProduct, hHrow] using this
  · -- `w'₄ = 0`
    have h2 := congrFun P.hwB 2
    simp only [vecMul, dotProduct, hd2, Pi.zero_apply] at h2
    have : X4 * ∑ k, w k * C (d k) = 0 := by
      rw [Finset.mul_sum, ← h2]; apply Finset.sum_congr rfl; intro k _; ring
    have := (mul_eq_zero.mp this).resolve_left hX4
    simpa [vecMul, dotProduct, hcol] using this
  · simpa [Matrix.mul_apply, hcol] using hAd0
  · simpa [Matrix.mul_apply, hcol] using hAd1
  · simpa [Matrix.mul_apply, hHrow] using heB0
  · simpa [Matrix.mul_apply, hHrow] using heB1

lemma not_mulConst_covec (G H : Matrix (Fin 5) (Fin 5) K) (hHG : H * G = 1)
    {w : Fin 5 → P6 K} (hw : ¬ IsMulConst w) : ¬ IsMulConst (w ᵥ* G.map (C : K → P6 K)) := by
  have : w ᵥ* G.map (C : K → P6 K) = (Gᵀ).map (C : K → P6 K) *ᵥ w := by
    rw [Matrix.transpose_map, mulVec_transpose]
  rw [this]
  exact not_mulConst_xf Hᵀ Gᵀ (by rw [← Matrix.transpose_mul, (mul_eq_one_comm_of_card_eq (Fin 5) (Fin 5) K rfl).mp hHG, transpose_one]) hw

/-- Step 4: both kernel vectors linear and primitive. -/
theorem step4 (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (P : Prob A B v w)
    (hv1 : HomVec 1 v) (hw1 : HomVec 1 w) (hpv : ¬ IsMulConst v) (hpw : ¬ IsMulConst w) :
    False := by
  obtain ⟨f, hf1, hf⟩ := B_kap_eq h2 P hv1 hpv
  obtain ⟨g, hg1, hg⟩ := B_kap_eq h2 P.transpose hw1 hpw
  by_cases hφf : phiX f = 0
  swap
  · exact bad_case h2 P hv1 hw1 hpv f hf hφf
  by_cases hφg : phiX g = 0
  swap
  · exact bad_case h2 P.transpose hw1 hv1 hpw g hg hφg
  obtain ⟨α, β, hfαβ⟩ := lin_of_phiX_zero hf1 hφf
  obtain ⟨α', β', hgαβ⟩ := lin_of_phiX_zero hg1 hφg
  have P' := P.shift hv1 hw1 ![0, 0, α', -β'] ![0, 0, α, -β]
  have hBk : (B - vecMulVec v (fun j => C (![0, 0, α, -β] j))) *ᵥ kap = 0 := by
    rw [Matrix.sub_mulVec, hf]
    funext k
    simp [vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_four, kappaHomog, hfαβ]
    ring
  have hkA : kap ᵥ* (A - vecMulVec (fun i => C (![0, 0, α', -β'] i)) w) = 0 := by
    rw [Matrix.vecMul_sub, ← mulVec_transpose, hg]
    funext j
    simp [vecMulVec_apply, vecMul, dotProduct, Fin.sum_univ_four, kappaHomog, hgαβ]
    ring
  obtain ⟨G, H, hGH, hHG, N⟩ := nf_of_kap P' hv1 hw1 hBk hkA
  exact N.false h2 (not_mulConst_xf G H hGH hpv) (not_mulConst_covec G H hHG hpw)

end

end Perm4.S3.Prop45
