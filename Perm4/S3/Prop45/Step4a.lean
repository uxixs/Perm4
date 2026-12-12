import Perm4.S3.Prop45.Step3

/-!
# Proposition 4.5, Step 4 (part a): the parallel lemma and primitivity
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

/-- `v` is a polynomial multiple of a constant vector. -/
def IsMulConst (v : Fin 5 → P6 K) : Prop := ∃ (ℓ : P6 K) (c : Fin 5 → K), v = fun i => ℓ * C (c i)

lemma not_mulConst_xf (G H : Matrix (Fin 5) (Fin 5) K) (hGH : G * H = 1) {v : Fin 5 → P6 K}
    (hv : ¬ IsMulConst v) : ¬ IsMulConst (H.map (C : K → P6 K) *ᵥ v) := by
  rintro ⟨ℓ, c, hc⟩
  apply hv
  refine ⟨ℓ, G *ᵥ c, ?_⟩
  have : v = G.map (C : K → P6 K) *ᵥ (H.map (C : K → P6 K) *ᵥ v) := by
    rw [mulVec_mulVec, map_mul_map_C G H hGH, one_mulVec]
  rw [this, hc]
  funext i
  simp [mulVec, dotProduct, map_sum, Finset.mul_sum, mul_comm, mul_left_comm]

lemma exists_nondvd_of_not_mulConst {v : Fin 5 → P6 K} (hv1 : HomVec 1 v)
    (hv : ¬ IsMulConst v) : ∃ i j, v i ≠ 0 ∧ ¬ v i ∣ v j := by
  by_contra h
  push_neg at h
  apply hv
  by_cases hz : v = 0
  · exact ⟨0, 0, by rw [hz]; funext i; simp⟩
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra h'; push_neg at h'; exact hz (funext h')
  have : ∀ j, ∃ c : K, v j = C c * v i0 := fun j =>
    Perm4S2.eq_C_mul_of_homog1_dvd_homog1 (hv1 i0) hi0 (hv1 j) (h i0 j hi0)
  choose c hc using this
  exact ⟨v i0, c, funext fun j => by rw [hc j, mul_comm]⟩

lemma hind_of_not_mulConst {v : Fin 5 → P6 K} (hv : ¬ IsMulConst v) (l1 l2 : P6 K)
    (a b : Fin 5 → K) (hvab : v = fun i => l1 * C (a i) + l2 * C (b i)) :
    ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  by_contra hne
  apply hv
  by_cases hs : s = 0
  · have ht : t ≠ 0 := fun ht => hne ⟨hs, ht⟩
    have hb : b = 0 := by
      funext i
      have := congrFun hst i
      simp [hs] at this
      exact this.resolve_left ht
    exact ⟨l1, a, by rw [hvab, hb]; funext i; simp⟩
  · have ha : ∀ i, a i = -(t / s) * b i := by
      intro i
      have := congrFun hst i
      simp at this
      field_simp
      linear_combination this
    refine ⟨l2 - C (t / s) * l1, b, ?_⟩
    rw [hvab]; funext i
    rw [ha i, map_mul, map_neg]; ring

/-- The parallel lemma. -/
theorem par (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (P : Prob A B v w)
    {u : Fin 5 → P6 K} (hAu : A *ᵥ u = 0) (hwu : w ⬝ᵥ u = 0) :
    ∃ α β : P6 K, (α ≠ 0 ∨ β ≠ 0) ∧ α • u + β • v = 0 := by
  let M : Matrix (Fin 5) (Fin 5) (P6 K) := fun i k => ![B i 0, B i 1, B i 2, u i, v i] k
  have hwM : w ᵥ* M = 0 := by
    funext k
    fin_cases k
    · have := congrFun P.hwB 0; simpa [M, vecMul, dotProduct] using this
    · have := congrFun P.hwB 1; simpa [M, vecMul, dotProduct] using this
    · have := congrFun P.hwB 2; simpa [M, vecMul, dotProduct] using this
    · simpa [M, vecMul, dotProduct] using hwu
    · simpa [M, vecMul, dotProduct] using P.hvw
  obtain ⟨γ, hγ, hMγ⟩ := exists_mulVec_of_vecMul M w P.hw hwM
  have hsplit : B *ᵥ ![γ 0, γ 1, γ 2, 0] + γ 3 • u + γ 4 • v = 0 := by
    funext i
    have := congrFun hMγ i
    simp [M, mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_four] at this ⊢
    linear_combination this
  have hT : TT *ᵥ ![γ 0, γ 1, γ 2, 0] = 0 := by
    have := congrArg (fun x => A *ᵥ x) hsplit
    simp only [mulVec_add, mulVec_smul, hAu, P.hAv, smul_zero, add_zero, mulVec_zero,
      mulVec_mulVec, P.lin.hAB] at this
    exact this
  have h0 := TT_inj h2 _ hT (by simp)
  have g0 : γ 0 = 0 := by simpa using congrFun h0 0
  have g1 : γ 1 = 0 := by simpa using congrFun h0 1
  have g2 : γ 2 = 0 := by simpa using congrFun h0 2
  refine ⟨γ 3, γ 4, ?_, ?_⟩
  · by_contra h
    push_neg at h
    apply hγ
    funext k; fin_cases k
    · exact g0
    · exact g1
    · exact g2
    · exact h.1
    · exact h.2
  · have hB0 : B *ᵥ ![γ 0, γ 1, γ 2, 0] = 0 := by
      rw [g0, g1, g2]; funext i; simp [mulVec, dotProduct, Fin.sum_univ_four]
    rw [hB0, zero_add] at hsplit
    exact hsplit

/-- Division by a primitive linear vector. -/
theorem div_prim {v : Fin 5 → P6 K} (hv1 : HomVec 1 v) {i j : Fin 5} (hvi : v i ≠ 0)
    (hnd : ¬ v i ∣ v j) {u : Fin 5 → P6 K} (hu2 : HomVec 2 u) {α β : P6 K}
    (hαβ : α ≠ 0 ∨ β ≠ 0) (h : α • u + β • v = 0) :
    ∃ f : P6 K, f.IsHomogeneous 1 ∧ u = f • v := by
  have hk : ∀ k, α * u k = -(β * v k) := by
    intro k; have := congrFun h k; simp at this; linear_combination this
  have hα : α ≠ 0 := by
    intro hα0
    have hβ : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα0)
    have := hk i
    rw [hα0, zero_mul] at this
    exact hvi ((mul_eq_zero.mp (neg_eq_zero.mp this.symm)).resolve_left hβ)
  have hprime := Perm4S2.prime_of_homog1_ne_zero (v i) (hv1 i) hvi
  have hij : u i * v j = u j * v i := by
    have : α * (u i * v j - u j * v i) = 0 := by
      linear_combination v j * hk i - v i * hk j
    have := (mul_eq_zero.mp this).resolve_left hα
    linear_combination this
  have hdvd : v i ∣ u i := by
    have : v i ∣ u i * v j := ⟨u j, by rw [hij, mul_comm]⟩
    exact (hprime.dvd_or_dvd this).resolve_right hnd
  obtain ⟨f, hf⟩ := hdvd
  have hfh : f.IsHomogeneous 1 :=
    Perm4S2.isHomogeneous_one_of_mul_isHomogeneous_two (hv1 i) hvi (by rw [← hf]; exact hu2 i)
  refine ⟨f, hfh, ?_⟩
  funext k
  have : α * v i * (u k - f * v k) = 0 := by
    linear_combination v i * hk k - v k * hk i + α * v k * hf
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (mul_ne_zero hα hvi)
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination h'

/-- The ring map killing `x₃, x₄`. -/
def phiX : P6 K →ₐ[K] P6 K := aeval (fun i : Fin 6 => if i = 0 ∨ i = 1 then 0 else X i)

/-- The ring map killing `y₁, y₂`. -/
def phiY : P6 K →ₐ[K] P6 K := aeval (fun i : Fin 6 => if i = 2 ∨ i = 3 then 0 else X i)

lemma lin_of_phiX_zero {p : P6 K} (hp : p.IsHomogeneous 1) (h : phiX p = 0) :
    ∃ α β : K, p = C α * X3 + C β * X4 := by
  set L := Perm4S2.linFormOfHomog1 p
  have hL : L.toPoly = p := Perm4S2.linFormOfHomog1_toPoly p hp
  rw [← hL] at h ⊢
  have hφ : phiX L.toPoly = C L.y1 * Y1 + C L.y2 * Y2 + C L.y3 * Y3 + C L.y4 * Y4 := by
    simp [phiX, LinForm.toPoly, X3, X4, Y1, Y2, Y3, Y4]
  rw [hφ] at h
  have e1 := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) h
  have e2 := congrArg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) h
  have e3 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 1, 0]) h
  have e4 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 1]) h
  simp [Y1, Y2, Y3, Y4] at e1 e2 e3 e4
  exact ⟨L.x3, L.x4, by simp [LinForm.toPoly, e1, e2, e3, e4]⟩

lemma lin_of_phiY_zero {p : P6 K} (hp : p.IsHomogeneous 1) (h : phiY p = 0) :
    ∃ α β : K, p = C α * Y1 + C β * Y2 := by
  set L := Perm4S2.linFormOfHomog1 p
  have hL : L.toPoly = p := Perm4S2.linFormOfHomog1_toPoly p hp
  rw [← hL] at h ⊢
  have hφ : phiY L.toPoly = C L.x3 * X3 + C L.x4 * X4 + C L.y3 * Y3 + C L.y4 * Y4 := by
    simp [phiY, LinForm.toPoly, X3, X4, Y1, Y2, Y3, Y4]
  rw [hφ] at h
  have e1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) h
  have e2 := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0]) h
  have e3 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 1, 0]) h
  have e4 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 1]) h
  simp [X3, X4, Y3, Y4] at e1 e2 e3 e4
  exact ⟨L.y1, L.y2, by simp [LinForm.toPoly, e1, e2, e3, e4]⟩

lemma X4_not_dvd_X3 : ¬ (X4 : P6 K) ∣ X3 := by
  rintro ⟨g, hg⟩
  have := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) hg
  simp [X3, X4] at this

lemma Y2_not_dvd_Y1 : ¬ (Y2 : P6 K) ∣ Y1 := by
  rintro ⟨g, hg⟩
  have := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) hg
  simp [Y1, Y2] at this

lemma X4_isHomogeneous : (X4 : P6 K).IsHomogeneous 1 := isHomogeneous_X _ _
lemma Y2_isHomogeneous : (Y2 : P6 K).IsHomogeneous 1 := isHomogeneous_X _ _

/-- `B κ` is a degree-2 vector. -/
lemma homVec_B_kap {B : Matrix (Fin 5) (Fin 4) (P6 K)} (hB : ∀ i j, (B i j).IsHomogeneous 1) :
    HomVec 2 (B *ᵥ kap) := by
  intro i
  simp only [mulVec, dotProduct]
  refine homog_sum fun k => ?_
  have hk : (kap (K := K) k).IsHomogeneous 1 := by
    fin_cases k <;> simp [kappaHomog] <;>
      first
      | exact isHomogeneous_zero _ _ _
      | exact isHomogeneous_X _ _
      | exact (isHomogeneous_X _ _).neg
  exact (hB i k).mul hk

/-- The parallel lemma, divided: `B κ = f v`. -/
theorem B_kap_eq (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (P : Prob A B v w)
    (hv1 : HomVec 1 v) (hpv : ¬ IsMulConst v) :
    ∃ f : P6 K, f.IsHomogeneous 1 ∧ B *ᵥ kap = f • v := by
  obtain ⟨i, j, hvi, hnd⟩ := exists_nondvd_of_not_mulConst hv1 hpv
  have hAu : A *ᵥ (B *ᵥ kap) = 0 := by rw [mulVec_mulVec, P.lin.hAB, TT_mulVec_kap]
  have hwu : w ⬝ᵥ (B *ᵥ kap) = 0 := by rw [dotProduct_mulVec, P.hwB, zero_dotProduct]
  obtain ⟨α, β, hαβ, h⟩ := par h2 P hAu hwu
  exact div_prim hv1 hvi hnd (homVec_B_kap P.lin.hB) hαβ h

/-- Bad case: if `f ∉ (x₃, x₄)` then `v ∈ span(x₃, x₄)⁵`, and Step 3 applies. -/
theorem bad_case (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (P : Prob A B v w)
    (hv1 : HomVec 1 v) (hw1 : HomVec 1 w) (hpv : ¬ IsMulConst v) (f : P6 K)
    (hf : B *ᵥ kap = f • v) (hφf : phiX f ≠ 0) : False := by
  have hv0 : ∀ k, phiX (v k) = 0 := by
    intro k
    have := congrArg phiX (congrFun hf k)
    have hl : phiX ((B *ᵥ kap) k) = 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_four, kappaHomog, phiX, X3, X4]
    rw [hl] at this
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hφf
  have : ∀ k, ∃ αβ : K × K, v k = X3 * C αβ.1 + X4 * C αβ.2 := by
    intro k
    obtain ⟨α, β, h⟩ := lin_of_phiX_zero (hv1 k) (hv0 k)
    exact ⟨(α, β), by rw [h]; ring⟩
  choose ab hab using this
  have hvab : v = fun k => X3 * C (ab k).1 + X4 * C (ab k).2 := funext hab
  exact step3 h2 P hw1 X3 X4 X4_isHomogeneous X4_ne_zero X4_not_dvd_X3 _ _ hvab
    (hind_of_not_mulConst hpv X3 X4 _ _ hvab)

end

end Perm4.S3.Prop45
