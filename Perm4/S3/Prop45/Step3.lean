import Perm4.S3.Prop45.Step12

/-!
# Proposition 4.5, Step 3: `v = λ₁ a + λ₂ b` with constant `a, b`

The core is `step3_core`: if `T = A₁ B₁ + c ρᵀ` with `A₁ : 4 × 3`, `B₁ : 3 × 4` linear,
`c ≠ 0` constant, and `B₁` has a nonzero left kernel vector, we reach a contradiction.
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

lemma C_ne_zero_iff' {a : K} : (C a : P6 K) ≠ 0 ↔ a ≠ 0 := by
  simp

/-- The degree argument: `s · P + e ℓ q = 0` with `s, P, ℓ ∈ (y₁, y₂)` forces `e = 0`. -/
lemma e_zero_of_identity (c0 c1 e : K) (hc : c0 ≠ 0 ∨ c1 ≠ 0) (P0 P1 : P6 K)
    (h : (C c1 * Y2 - C c0 * Y1) * (Y1 * P0 - Y2 * P1) +
      C e * ((C c0 * Y1 + C c1 * Y2) * qPoly) = 0) : e = 0 := by
  classical
  let φ : P6 K →ₐ[K] P6 K := aeval (fun i : Fin 6 => if i = 2 ∨ i = 3 then 0 else X i)
  have φY1 : φ Y1 = 0 := by simp [φ, Y1]
  have φY2 : φ Y2 = 0 := by simp [φ, Y2]
  have φq : φ qPoly = qPoly := by simp [φ, qPoly, X3, X4, Y3, Y4]
  have φC : ∀ a : K, φ (C a) = C a := fun a => by simp [φ]
  have key : ∀ (j : Fin 6) (a b : K), pderiv j Y1 = C a → pderiv j Y2 = C b →
      pderiv j (qPoly (K := K)) = 0 → C e * (qPoly * (C c0 * C a + C c1 * C b)) = 0 := by
    intro j a b ha hb hq
    have h1 := congrArg (fun p => φ (pderiv j p)) h
    simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C, ha, hb,
      hq, φY1, φY2, φq, φC, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      zero_sub, sub_self, neg_zero] at h1
    linear_combination h1
  have hq0 : ∀ j : Fin 6, j = 2 ∨ j = 3 → pderiv j (qPoly (K := K)) = 0 := by
    intro j hj
    rcases hj with rfl | rfl <;> simp [qPoly, X3, X4, Y3, Y4, pderiv_X]
  have k2 := key 2 1 0 (by simp [Y1]) (by simp [Y2, pderiv_X]) (hq0 2 (Or.inl rfl))
  have k3 := key 3 0 1 (by simp [Y1, pderiv_X]) (by simp [Y2]) (hq0 3 (Or.inr rfl))
  have hqne := qPoly_ne_zero (K := K)
  simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at k2 k3
  have e2 : e * c0 = 0 := by
    have : C (e * c0) * qPoly = (0 : P6 K) := by rw [map_mul]; linear_combination k2
    rcases mul_eq_zero.mp this with h' | h'
    · exact (MvPolynomial.C_eq_zero).mp h'
    · exact absurd h' hqne
  have e3 : e * c1 = 0 := by
    have : C (e * c1) * qPoly = (0 : P6 K) := by rw [map_mul]; linear_combination k3
    rcases mul_eq_zero.mp this with h' | h'
    · exact (MvPolynomial.C_eq_zero).mp h'
    · exact absurd h' hqne
  rcases hc with hc | hc
  · exact (mul_eq_zero.mp e2).resolve_right hc
  · exact (mul_eq_zero.mp e3).resolve_right hc

/-- Step 3 core. -/
theorem step3_core (h2 : (2 : K) ≠ 0) (A1 : Matrix (Fin 4) (Fin 3) (P6 K))
    (B1 : Matrix (Fin 3) (Fin 4) (P6 K)) (hB1 : ∀ i j, (B1 i j).IsHomogeneous 1)
    (c : Fin 4 → K) (hc : c ≠ 0) (ρ : Fin 4 → P6 K)
    (hT : TT = A1 * B1 + vecMulVec (fun i => C (c i)) ρ)
    (ŵ : Fin 3 → P6 K) (hŵ : ŵ ≠ 0) (hŵB : ŵ ᵥ* B1 = 0) : False := by
  set cc : Fin 4 → P6 K := fun i => C (c i) with hcc
  -- `B₁ u = 0` forces `T u ∈ span c`.
  have hTu : ∀ u, B1 *ᵥ u = 0 → TT *ᵥ u = (ρ ⬝ᵥ u) • cc := by
    intro u hu
    rw [hT, add_mulVec, ← mulVec_mulVec, hu, mulVec_zero, zero_add]
    funext i
    simp [vecMulVec, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    try simp only [mul_assoc]
  -- Step (1): `κ · c = 0`.
  have hkc : kap ⬝ᵥ cc = 0 := by
    by_contra hkc
    let B1s : Matrix (Fin 3) (Fin 3) (P6 K) := fun i j => ![B1 i 0, B1 i 1, B1 i 2] j
    have hŵs : ŵ ᵥ* B1s = 0 := by
      funext j
      fin_cases j
      · have := congrFun hŵB 0; simpa [B1s, vecMul, dotProduct] using this
      · have := congrFun hŵB 1; simpa [B1s, vecMul, dotProduct] using this
      · have := congrFun hŵB 2; simpa [B1s, vecMul, dotProduct] using this
    obtain ⟨α, hα, hBα⟩ := exists_mulVec_of_vecMul B1s ŵ hŵ hŵs
    set u : Fin 4 → P6 K := ![α 0, α 1, α 2, 0] with hu
    have hBu : B1 *ᵥ u = 0 := by
      funext i
      have := congrFun hBα i
      simpa [B1s, u, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] using this
    have hTu' := hTu u hBu
    have hk : kap ⬝ᵥ (TT *ᵥ u) = 0 := by
      rw [dotProduct_mulVec, kap_vecMul_TT, zero_dotProduct]
    rw [hTu', dotProduct_smul, smul_eq_mul] at hk
    have hρ : ρ ⬝ᵥ u = 0 := (mul_eq_zero.mp hk).resolve_right hkc
    rw [hρ, zero_smul] at hTu'
    have := TT_inj h2 u hTu' (by simp [u])
    apply hα
    funext i
    fin_cases i
    · exact congrFun this 0
    · exact congrFun this 1
    · exact congrFun this 2
  have hc23 : c 2 = 0 ∧ c 3 = 0 := by
    have hk : X3 * C (c 2) - X4 * C (c 3) = (0 : P6 K) := by
      have := hkc
      simp [kappaHomog, dotProduct, Fin.sum_univ_four, cc] at this
      linear_combination this
    have e1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) hk
    have e2 := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0]) hk
    simp [X3, X4] at e1 e2
    exact ⟨e1, e2⟩
  obtain ⟨hc2, hc3⟩ := hc23
  have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hc
    funext i; fin_cases i
    · exact h.1
    · exact h.2
    · exact hc2
    · exact hc3
  set s : P6 K := C (c 1) * Y2 - C (c 0) * Y1 with hs
  have hsne : s ≠ 0 := by
    intro h0
    have e1 := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) h0
    have e2 := congrArg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) h0
    simp [hs, Y1, Y2] at e1 e2
    rcases hc01 with h | h
    · exact h e1
    · exact h e2
  -- Rows `2` and `c₁ T₀ - c₀ T₁` of `T u` vanish when `B₁ u = 0`.
  have hrows : ∀ u, B1 *ᵥ u = 0 →
      (TT *ᵥ u) 2 = 0 ∧ C (c 1) * (TT *ᵥ u) 0 - C (c 0) * (TT *ᵥ u) 1 = 0 := by
    intro u hu
    rw [hTu u hu]
    refine ⟨by simp [cc, hc2], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, cc]
    ring
  -- Step (3): the kernel claim.
  have claim : ∀ z : Fin 4 → P6 K, (TT *ᵥ z) 2 = 0 →
      C (c 1) * (TT *ᵥ z) 0 - C (c 0) * (TT *ᵥ z) 1 = 0 → B1 *ᵥ z = 0 := by
    intro z hz2 hzp
    set y := B1 *ᵥ z with hy
    let M3 : Matrix (Fin 3) (Fin 3) (P6 K) := fun i k => ![B1 i 0, B1 i 2, y i] k
    have hŵM : ŵ ᵥ* M3 = 0 := by
      funext k
      fin_cases k
      · have := congrFun hŵB 0; simpa [M3, vecMul, dotProduct] using this
      · have := congrFun hŵB 2; simpa [M3, vecMul, dotProduct] using this
      · have : ŵ ⬝ᵥ y = 0 := by rw [hy, dotProduct_mulVec, hŵB, zero_dotProduct]
        simpa [M3, vecMul, dotProduct] using this
    obtain ⟨β, hβ, hMβ⟩ := exists_mulVec_of_vecMul M3 ŵ hŵ hŵM
    set z' : Fin 4 → P6 K := ![β 0, 0, β 1, 0] + β 2 • z with hz'
    have hBz' : B1 *ᵥ z' = 0 := by
      rw [hz', mulVec_add, mulVec_smul, ← hy]
      funext i
      have := congrFun hMβ i
      simp [M3, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] at this ⊢
      linear_combination this
    obtain ⟨r2, rp⟩ := hrows z' hBz'
    rw [hz', mulVec_add, mulVec_smul] at r2 rp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz2] at r2 rp
    have hβ0 : β 0 = 0 := by
      have : Y2 * X4 * β 0 = 0 := by
        simpa [TMat, mulVec, dotProduct, Fin.sum_univ_four] using r2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero Y2_ne_zero X4_ne_zero)
      · exact h
    have hβ1 : β 1 = 0 := by
      have h' : C (c 1) * (TT *ᵥ ![β 0, 0, β 1, 0]) 0 -
          C (c 0) * (TT *ᵥ ![β 0, 0, β 1, 0]) 1 = 0 := by
        linear_combination rp - β 2 * hzp
      simp [TMat, qExpr, mulVec, dotProduct, Fin.sum_univ_four, hβ0] at h'
      have : s * X4 * β 1 = 0 := by rw [hs]; linear_combination h'
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_ne_zero hsne X4_ne_zero)
      · exact h
    have hβ2 : β 2 ≠ 0 := by
      intro h; apply hβ; funext k; fin_cases k
      · exact hβ0
      · exact hβ1
      · exact h
    funext i
    have := congrFun hMβ i
    simp [M3, mulVec, dotProduct, Fin.sum_univ_three, hβ0, hβ1] at this
    rcases this with h | h
    · exact h
    · exact absurd h hβ2
  -- Step (4): `B₁ κ = 0`.
  have hBk := claim kap (by rw [TT_mulVec_kap]; rfl) (by rw [TT_mulVec_kap]; simp)
  have he' : ∀ i, ∃ e : K, B1 i 2 = C e * X4 ∧ B1 i 3 = C e * X3 := by
    intro i
    have hi := congrFun hBk i
    simp [kappaHomog, mulVec, dotProduct, Fin.sum_univ_four] at hi
    have := X3_mul_eq_X4_mul (Perm4S2.linFormOfHomog1 (B1 i 2))
      (Perm4S2.linFormOfHomog1 (B1 i 3))
      (by rw [Perm4S2.linFormOfHomog1_toPoly _ (hB1 i 2),
            Perm4S2.linFormOfHomog1_toPoly _ (hB1 i 3)]; linear_combination hi)
    rw [Perm4S2.linFormOfHomog1_toPoly _ (hB1 i 2),
      Perm4S2.linFormOfHomog1_toPoly _ (hB1 i 3)] at this
    exact this
  -- Step (5): `B₁ θ = 0` forces `e = 0`.
  set ℓ : P6 K := C (c 0) * Y1 + C (c 1) * Y2 with hℓ
  set θ : Fin 4 → P6 K := ![Y1 * s, -(Y2 * s), Y3 * ℓ, Y4 * ℓ] with hθ
  have hBθ := claim θ
    (by simp [θ, TMat, mulVec, dotProduct, Fin.sum_univ_four]; ring)
    (by simp [θ, TMat, qExpr, mulVec, dotProduct, Fin.sum_univ_four, hs, hℓ]; ring)
  have hcol2 : ∀ i, B1 i 2 = 0 := by
    intro i
    obtain ⟨e, he2, he3⟩ := he' i
    have hi := congrFun hBθ i
    simp [θ, mulVec, dotProduct, Fin.sum_univ_four, he2, he3] at hi
    have := e_zero_of_identity (c 0) (c 1) e hc01 (B1 i 0) (B1 i 1)
      (by rw [← hs, ← hℓ]; simp only [qPoly]; linear_combination hi)
    rw [he2, this, map_zero, zero_mul]
  -- Step (6): contradiction in column 2.
  have hBe2 : B1 *ᵥ (Pi.single 2 1) = 0 := by
    funext i; simp [mulVec, dotProduct, Pi.single_apply, hcol2]
  obtain ⟨-, rp⟩ := hrows _ hBe2
  have : s * X4 = 0 := by
    simp [TMat, mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] at rp
    rw [hs]; linear_combination rp
  exact mul_ne_zero hsne X4_ne_zero this

/-- If two columns (`3`, `4`) of `A` vanish we are at width 3. -/
theorem no_two_zero_cols {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    (hF : LinFact A B) (h3 : ∀ i, A i 3 = 0) (h4 : ∀ i, A i 4 = 0) : False := by
  let A₃ : Matrix (Fin 4) (Fin 3) (P6 K) := fun i k => ![A i 0, A i 1, A i 2] k
  let B₃ : Matrix (Fin 3) (Fin 4) (P6 K) := fun k j => ![B 0 j, B 1 j, B 2 j] k
  apply Perm4S2.no_width3_TMat_P6 A₃ B₃
    (fun i r => by fin_cases r <;> exact hF.hA _ _) (fun r j => by fin_cases r <;> exact hF.hB _ _)
  show A₃ * B₃ = TT
  rw [← hF.hAB]
  funext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [A₃, B₃, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three, h3, h4]

lemma vecMulVec_mul_eq {x : Fin 4 → P6 K} {w : Fin 5 → P6 K} (B : Matrix (Fin 5) (Fin 4) (P6 K)) :
    vecMulVec x w * B = vecMulVec x (w ᵥ* B) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- Linear form division: from `λ₁ x + λ₂ y = 0` with `x, y` linear we get
`x = c λ₂` and `y = -c λ₁`. -/
lemma split_lin_pair (l1 l2 x y : P6 K) (hl2 : l2.IsHomogeneous 1) (hl2ne : l2 ≠ 0)
    (hnd : ¬ l2 ∣ l1) (hx : x.IsHomogeneous 1) (h : l1 * x + l2 * y = 0) :
    ∃ c : K, x = C c * l2 ∧ y = -(C c * l1) := by
  have hprime := Perm4S2.prime_of_homog1_ne_zero l2 hl2 hl2ne
  have hdvd : l2 ∣ l1 * x := ⟨-y, by linear_combination h⟩
  have hdx : l2 ∣ x := (hprime.dvd_or_dvd hdvd).resolve_left hnd
  obtain ⟨c, hc⟩ := Perm4S2.eq_C_mul_of_homog1_dvd_homog1 hl2 hl2ne hx hdx
  refine ⟨c, hc, ?_⟩
  have : l2 * (y + C c * l1) = 0 := by rw [hc] at h; linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hl2ne
  · linear_combination h'

/-- Step 3. -/
theorem step3 (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (P : Prob A B v w)
    (hw1 : HomVec 1 w) (l1 l2 : P6 K) (hl2 : l2.IsHomogeneous 1) (hl2ne : l2 ≠ 0)
    (hnd : ¬ l2 ∣ l1) (a b : Fin 5 → K)
    (hv : v = fun i => l1 * C (a i) + l2 * C (b i))
    (hind : ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0) : False := by
  set ca : Fin 5 → P6 K := fun i => C (a i) with hca
  set cb : Fin 5 → P6 K := fun i => C (b i) with hcb
  have hvd : v = l1 • ca + l2 • cb := by
    rw [hv]; funext i; simp [ca, cb, smul_eq_mul]
  have hAv := P.hAv
  rw [hvd, mulVec_add, mulVec_smul, mulVec_smul] at hAv
  have hAca_h : ∀ i, ((A *ᵥ ca) i).IsHomogeneous 1 := by
    intro i; simp only [mulVec, dotProduct, ca]
    exact homog_sum fun k => homog_mul_C (P.lin.hA i k) (a k)
  have hci : ∀ i, ∃ ci : K, (A *ᵥ ca) i = C ci * l2 ∧ (A *ᵥ cb) i = -(C ci * l1) := by
    intro i
    have := congrFun hAv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact split_lin_pair l1 l2 _ _ hl2 hl2ne hnd (hAca_h i) this
  choose c hcA hcB using hci
  have hwv := P.hvw
  rw [hvd, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hwv
  have hwca_h : (w ⬝ᵥ ca).IsHomogeneous 1 := by
    simp only [dotProduct, ca]
    exact homog_sum fun k => homog_mul_C (hw1 k) (a k)
  obtain ⟨t, htA, htB⟩ := split_lin_pair l1 l2 _ _ hl2 hl2ne hnd hwca_h hwv
  obtain ⟨G, H, hGH, hHG, hG3, hG4⟩ := exists_basis_two a b hind
  have P' := P.xf G H hGH hHG
  set A' := A * G.map (C : K → P6 K) with hA'
  set B' := H.map (C : K → P6 K) * B with hB'
  set w' := w ᵥ* G.map (C : K → P6 K) with hw'
  have hA'3 : ∀ i, A' i 3 = C (c i) * l2 := by
    intro i; rw [← hcA i]; simp [A', Matrix.mul_apply, mulVec, dotProduct, ca, hG3]
  have hA'4 : ∀ i, A' i 4 = -(C (c i) * l1) := by
    intro i; rw [← hcB i]; simp [A', Matrix.mul_apply, mulVec, dotProduct, cb, hG4]
  have hw'3 : w' 3 = C t * l2 := by
    rw [← htA]; simp [w', vecMul, dotProduct, ca, hG3]
  have hw'4 : w' 4 = -(C t * l1) := by
    rw [← htB]; simp [w', vecMul, dotProduct, cb, hG4]
  by_cases ht : t = 0
  · have hw'3' : w' 3 = 0 := by rw [hw'3, ht, map_zero, zero_mul]
    have hw'4' : w' 4 = 0 := by rw [hw'4, ht, map_zero, zero_mul, neg_zero]
    by_cases hc0 : c = 0
    · exact no_two_zero_cols P'.lin (fun i => by rw [hA'3, hc0]; simp)
        (fun i => by rw [hA'4, hc0]; simp)
    · let A1 : Matrix (Fin 4) (Fin 3) (P6 K) := fun i k => ![A' i 0, A' i 1, A' i 2] k
      let B1 : Matrix (Fin 3) (Fin 4) (P6 K) := fun k j => ![B' 0 j, B' 1 j, B' 2 j] k
      let ρ : Fin 4 → P6 K := fun j => l2 * B' 3 j - l1 * B' 4 j
      let ŵ : Fin 3 → P6 K := fun k => ![w' 0, w' 1, w' 2] k
      refine step3_core h2 A1 B1 (fun i j => by fin_cases i <;> exact P'.lin.hB _ _) c hc0 ρ
        ?_ ŵ ?_ ?_
      · rw [← P'.lin.hAB]
        funext i j
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp [A1, B1, ρ, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
          vecMulVec_apply, hA'3, hA'4]
        ring
      · intro h0
        apply P'.hw
        funext k
        fin_cases k
        · exact congrFun h0 0
        · exact congrFun h0 1
        · exact congrFun h0 2
        · exact hw'3'
        · exact hw'4'
      · funext j
        have := congrFun P'.hwB j
        simpa [ŵ, B1, vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, hw'3', hw'4']
          using this
  · set x : Fin 4 → P6 K := fun i => C (t⁻¹ * c i) with hx
    have hLF : LinFact (A' - vecMulVec x w') B' := by
      refine ⟨fun i j => ?_, P'.lin.hB, ?_⟩
      · simp only [Matrix.sub_apply, vecMulVec_apply, x]
        exact (P'.lin.hA i j).sub ((xf_homCovec G hw1 j).C_mul _)
      · rw [Matrix.sub_mul, vecMulVec_mul_eq, P'.hwB]
        simp [P'.lin.hAB]
    refine no_two_zero_cols hLF (fun i => ?_) (fun i => ?_)
    · simp only [Matrix.sub_apply, vecMulVec_apply, x, hA'3, hw'3]
      rw [← mul_assoc, ← map_mul, mul_assoc, show t⁻¹ * (c i * t) = c i by field_simp]; ring
    · simp only [Matrix.sub_apply, vecMulVec_apply, x, hA'4, hw'4]
      rw [mul_neg, ← mul_assoc, ← map_mul, mul_assoc, show t⁻¹ * (c i * t) = c i by field_simp]; ring

end

end Perm4.S3.Prop45
