import Mathlib
import Perm4.S2.Irreducibility

open Matrix

namespace Perm4S2

noncomputable section

variable (K : Type*) [Field K]

/-- Over a domain R, if det(N) ≠ 0 and N * E = 0 for a square matrix N, then E = 0. -/
lemma eq_zero_of_mul_eq_zero_of_det_ne_zero
    {R : Type*} [CommRing R] [IsDomain R] {n m : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n R) (E : Matrix n m R)
    (hdet : N.det ≠ 0) (hNE : N * E = 0) : E = 0 := by
  have h1 : N.det • E = 0 := by
    calc N.det • E = (N.det • (1 : Matrix n n R)) * E := by simp
      _ = (N.adjugate * N) * E := by rw [Matrix.adjugate_mul]
      _ = N.adjugate * (N * E) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hNE, Matrix.mul_zero]
  apply Matrix.ext; intro i j
  have hij : N.det * E i j = 0 := by
    have := congrArg (fun M => M i j) h1
    simpa using this
  exact (mul_eq_zero.mp hij).resolve_left hdet

/-! ### Type (I): A_{bot,0} = p e₄ᵀ (p ∈ L₀² \ {0}) -/

/-- Type (I), deg(g) = 0: w_{1,4} = w_{2,4} = 0 and A₀' w₁' = A₀' w₂' = 0 when A₀' is injective. -/
theorem typeI_deg0_rows_vanish
    (A0' : Matrix (Fin 2) (Fin 3) (R4 K))
    (w1' w2' : Fin 3 → R4 K)
    (hinj : ∀ u : Fin 3 → R4 K, A0' *ᵥ u = 0 → u = 0)
    (hw1 : A0' *ᵥ w1' = 0) (hw2 : A0' *ᵥ w2' = 0) :
    w1' = 0 ∧ w2' = 0 :=
  ⟨hinj w1' hw1, hinj w2' hw2⟩

/-- Type (I), deg(g) = 2: if h = 0 and c₁ = c₂ = 0, then v₄ = 0 and A_{top,0} v = 0
    gives v₁ = v₂ = 0. -/
theorem typeI_deg2_h_zero
    (A12 : Matrix (Fin 2) (Fin 2) (R4 K))
    (a3 : Fin 2 → R4 K)
    (v1 v2 v3 : R4 K)
    (hdet : A12.det ≠ 0)
    (ha3_zero : a3 = 0)
    (heq : A12 *ᵥ ![v1, v2] + v3 • a3 = 0) :
    v1 = 0 ∧ v2 = 0 := by
  rw [ha3_zero, smul_zero, add_zero] at heq
  have hadj : A12.det • (![v1, v2] : Fin 2 → R4 K) = 0 := by
    calc A12.det • (![v1, v2] : Fin 2 → R4 K)
        = (A12.det • (1 : Matrix (Fin 2) (Fin 2) (R4 K))) *ᵥ ![v1, v2] := by simp
      _ = (A12.adjugate * A12) *ᵥ ![v1, v2] := by rw [Matrix.adjugate_mul]
      _ = A12.adjugate *ᵥ (A12 *ᵥ ![v1, v2]) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [heq, Matrix.mulVec_zero]
  have hv1 : v1 = 0 := by
    have := congrFun hadj 0
    exact (mul_eq_zero.mp (by simpa using this)).resolve_left hdet
  have hv2 : v2 = 0 := by
    have := congrFun hadj 1
    exact (mul_eq_zero.mp (by simpa using this)).resolve_left hdet
  exact ⟨hv1, hv2⟩

/-- Type (I), deg(g) = 2: if h ≠ 0 and (c₁, c₂) ≠ (0, 0), p = h u reduces to Type (II). -/
theorem typeI_deg2_reduces_to_typeII
    (u : Fin 2 → R4 K) (h : R4 K) :
    Matrix.vecMulVec (h • u) (![0, 0, 0, 1] : Fin 4 → R4 K) =
    Matrix.vecMulVec u (h • (![0, 0, 0, 1] : Fin 4 → R4 K)) := by
  apply Matrix.ext; intro i j
  simp [Matrix.vecMulVec]
  ring

/-! ### Type (II): A_{bot,0} = u ℓᵀ → rk(N₀) = 3 & Branches 1, 2a, 2b -/

/-- Type (II), Branch 1: rk(B_{right,0}) = 0 with width 4 forces im(D₁) ⊕ im(D₂) = K⁴,
    contradicting ℓᵀ D₁ = 0, ℓᵀ D₂ = 0 for nonzero ℓ. -/
theorem typeII_branch1
    (Atop0 : Matrix (Fin 2) (Fin 4) (R4 K))
    (D1 D2 : Matrix (Fin 4) (Fin 2) K)
    (ℓ : Matrix (Fin 1) (Fin 4) (R4 K))
    (hℓ_ne : ℓ ≠ 0)
    (hD1 : Atop0 * D1.map (MvPolynomial.C : K → R4 K) = !![0, 0; MvPolynomial.X 2, MvPolynomial.X 1])
    (hD2 : Atop0 * D2.map (MvPolynomial.C : K → R4 K) = !![MvPolynomial.X 2, MvPolynomial.X 1; 0, 0])
    (hℓ1 : ℓ * D1.map (MvPolynomial.C : K → R4 K) = 0)
    (hℓ2 : ℓ * D2.map (MvPolynomial.C : K → R4 K) = 0) :
    False := by
  let D : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) K := Matrix.fromCols D1 D2
  have hinj : Function.Injective D.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let c1 : Fin 2 → K := fun i => v (Sum.inl i)
    let c2 : Fin 2 → K := fun i => v (Sum.inr i)
    have hsum : D1 *ᵥ c1 + D2 *ᵥ c2 = 0 := by
      funext i
      have hi := congrFun hv i
      simpa [D, c1, c2, Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type] using hi
    have hlift : (D1.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c1) +
                 (D2.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c2) = 0 := by
      funext i
      have hi := congrArg (MvPolynomial.C : K → R4 K) (congrFun hsum i)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hi
    have hA : Atop0 *ᵥ ((D1.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c1)) +
              Atop0 *ᵥ ((D2.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c2)) = 0 := by
      rw [← Matrix.mulVec_add, hlift, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD1, hD2] at hA
    have hrow0 : (MvPolynomial.X 2 * MvPolynomial.C (c2 0) +
                 MvPolynomial.X 1 * MvPolynomial.C (c2 1) : R4 K) = 0 := by
      have := congrFun hA 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hrow1 : (MvPolynomial.X 2 * MvPolynomial.C (c1 0) +
                 MvPolynomial.X 1 * MvPolynomial.C (c1 1) : R4 K) = 0 := by
      have := congrFun hA 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hc20 : c2 0 = 0 := by
      have := congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → K)) hrow0; simpa using this
    have hc21 : c2 1 = 0 := by
      have := congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → K)) hrow0; simpa using this
    have hc10 : c1 0 = 0 := by
      have := congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → K)) hrow1; simpa using this
    have hc11 : c1 1 = 0 := by
      have := congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → K)) hrow1; simpa using this
    funext x
    rcases x with i | i <;> fin_cases i
    · exact hc10
    · exact hc11
    · exact hc20
    · exact hc21
  have hsurj : Function.Surjective D.mulVecLin := by
    have hfin : Module.finrank K (Fin 2 ⊕ Fin 2 → K) = Module.finrank K (Fin 4 → K) := by
      simp [Module.finrank_pi_fintype]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  apply hℓ_ne
  apply Matrix.ext; intro i j
  fin_cases i
  obtain ⟨v, hv⟩ := hsurj (Pi.single j (1 : K))
  let c1 : Fin 2 → K := fun k => v (Sum.inl k)
  let c2 : Fin 2 → K := fun k => v (Sum.inr k)
  have hv_split : D1 *ᵥ c1 + D2 *ᵥ c2 = Pi.single j (1 : K) := by
    funext r
    have hr := congrFun hv r
    simpa [D, c1, c2, Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type] using hr
  have hv_lift : (D1.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c1) +
                 (D2.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c2) =
                 Pi.single j (1 : R4 K) := by
    funext r
    have hr := congrArg (MvPolynomial.C : K → R4 K) (congrFun hv_split r)
    by_cases hrj : r = j
    · subst hrj; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hr
    · simpa [hrj, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hr
  have hzero : (ℓ *ᵥ (Pi.single j (1 : R4 K))) 0 = 0 := by
    rw [← hv_lift, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hℓ1, hℓ2]
    simp
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hzero

/-- Type (II), Branch 2a: B_{right,0} = k mᵀ → adjugate elimination + irreducibility of q. -/
theorem typeII_branch2a
    (N0' : Matrix (Fin 3) (Fin 3) (R4 K))
    (D1' B0' : Matrix (Fin 3) (Fin 2) (R4 K))
    (w1' ar : Matrix (Fin 3) (Fin 1) (R4 K))
    (mT : Matrix (Fin 1) (Fin 2) (R4 K))
    (s2' : Matrix (Fin 1) (Fin 3) (R4 K))
    (v04 ξ2 : R4 K)
    (hdet : N0'.det ≠ 0)
    (hv04_lin : IsLinearForm K v04) (hv04_ne : v04 ≠ 0)
    (hξ2_lin : IsLinearForm K ξ2) (hξ2_ne : ξ2 ≠ 0)
    (hw1 : N0' * w1' = (-v04) • ar)
    (hB0 : N0' * B0' = !![0, qPoly K; qPoly K, 0; 0, 0])
    (hD1 : N0' * D1' + ar * mT = !![0, 0; MvPolynomial.X 2, MvPolynomial.X 1; 0, 0])
    (hs2 : s2' * B0' = !![ξ2, 0]) :
    False := by
  let U3 : Matrix (Fin 3) (Fin 2) (R4 K) := !![0, qPoly K; qPoly K, 0; 0, 0]
  let X2 : Matrix (Fin 2) (Fin 2) (R4 K) := !![MvPolynomial.X 2, MvPolynomial.X 1; 0, 0]
  let R3 : Matrix (Fin 3) (Fin 2) (R4 K) := !![0, 0; MvPolynomial.X 2, MvPolynomial.X 1; 0, 0]
  have hU3X2 : U3 * X2 = qPoly K • R3 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [U3, X2, R3, Matrix.mul_apply, Fin.sum_univ_two]
  let E : Matrix (Fin 3) (Fin 2) (R4 K) :=
    qPoly K • (v04 • D1' - w1' * mT) - v04 • (B0' * X2)
  have hNE : N0' * E = 0 := by
    calc N0' * E
        = qPoly K • (v04 • (N0' * D1') - (N0' * w1') * mT) - v04 • ((N0' * B0') * X2) := by
          simp [E, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = qPoly K • (v04 • (N0' * D1') - ((-v04) • ar) * mT) - v04 • (U3 * X2) := by
          rw [hw1, hB0]
      _ = qPoly K • (v04 • (N0' * D1' + ar * mT)) - v04 • (qPoly K • R3) := by
          rw [hU3X2]
          apply Matrix.ext; intro i j
          simp [Matrix.smul_mul]
      _ = qPoly K • (v04 • R3) - v04 • (qPoly K • R3) := by rw [hD1]
      _ = 0 := by apply Matrix.ext; intro i j; simp; ring
  have hE : E = 0 := eq_zero_of_mul_eq_zero_of_det_ne_zero N0' E hdet hNE
  have hs2E : s2' * E = 0 := by rw [hE, Matrix.mul_zero]
  have h00 : qPoly K * (v04 * (s2' * D1') 0 0 - ((s2' * w1') * mT) 0 0) -
             v04 * (ξ2 * MvPolynomial.X 2) = 0 := by
    have hstep : s2' * E =
        qPoly K • (v04 • (s2' * D1') - (s2' * w1') * mT) - v04 • ((s2' * B0') * X2) := by
      simp [E, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hs2] at hstep
    have hc := congrArg (fun M => M 0 0) (hs2E.symm.trans hstep)
    simpa [X2, Matrix.mul_apply, Fin.sum_univ_two] using hc.symm
  have hdvd : qPoly K ∣ v04 * ξ2 * MvPolynomial.X 2 := by
    refine ⟨v04 * (s2' * D1') 0 0 - ((s2' * w1') * mT) 0 0, ?_⟩
    linear_combination -h00
  have hx4_lin : IsLinearForm K (MvPolynomial.X 2 : R4 K) :=
    ⟨0, 0, 1, 0, by simp⟩
  have hx4_ne : (MvPolynomial.X 2 : R4 K) ≠ 0 := MvPolynomial.X_ne_zero 2
  exact not_qPoly_dvd_mul_three_linear K hv04_lin hξ2_lin hx4_lin hv04_ne hξ2_ne hx4_ne hdvd

/-- Type (II), Branch 2b: B_{right,0} = f cᵀ → evaluation at y₃ = y₄ = 0 contradiction. -/
theorem typeII_branch2b
    (s2 d3 : Fin 4 → K)
    (f b1 : Fin 4 → R4 K)
    (ψ φ : R4 K)
    (a1 a2 b1c b2c : K)
    (hψ_ne : ψ ≠ 0)
    (hker : ψ • (qPoly K • (MvPolynomial.C ∘ d3) -
            (MvPolynomial.C a1 * MvPolynomial.X 1 + MvPolynomial.C a2 * MvPolynomial.X 2 : R4 K) • b1)
            = φ • f)
    (hs2f : (MvPolynomial.C ∘ s2) ⬝ᵥ f = 0)
    (hs2b1 : (MvPolynomial.C ∘ s2) ⬝ᵥ b1 =
             MvPolynomial.C b1c * MvPolynomial.X 1 + MvPolynomial.C b2c * MvPolynomial.X 2)
    (hζ_ne : (MvPolynomial.C a1 * MvPolynomial.X 1 + MvPolynomial.C a2 * MvPolynomial.X 2 : R4 K) ≠ 0)
    (hξ_ne : (MvPolynomial.C b1c * MvPolynomial.X 1 + MvPolynomial.C b2c * MvPolynomial.X 2 : R4 K) ≠ 0) :
    False := by
  set ζ2 : R4 K := MvPolynomial.C a1 * MvPolynomial.X 1 + MvPolynomial.C a2 * MvPolynomial.X 2
  set ξ2 : R4 K := MvPolynomial.C b1c * MvPolynomial.X 1 + MvPolynomial.C b2c * MvPolynomial.X 2
  have hdot : ψ * (qPoly K * MvPolynomial.C (s2 ⬝ᵥ d3) - ζ2 * ξ2) = 0 := by
    have h1 := congrArg (fun v => (MvPolynomial.C ∘ s2) ⬝ᵥ v) hker
    have hsd : ((MvPolynomial.C : K → R4 K) ∘ s2) ⬝ᵥ ((MvPolynomial.C : K → R4 K) ∘ d3) =
        (MvPolynomial.C (s2 ⬝ᵥ d3) : R4 K) := by
      simp [dotProduct, map_sum, map_mul]
    simpa [dotProduct_smul, dotProduct_sub, hsd, hs2b1, hs2f, mul_sub] using h1
  have hqeq : qPoly K * MvPolynomial.C (s2 ⬝ᵥ d3) = ζ2 * ξ2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left hψ_ne)
  let π : R4 K →ₐ[K] R4 K :=
    MvPolynomial.aeval (fun i : Fin 4 =>
      if i = 0 ∨ i = 3 then (0 : R4 K) else MvPolynomial.X i)
  have hπq : π (qPoly K) = 0 := by simp [π, qPoly]
  have hπζ : π ζ2 = ζ2 := by simp [π, ζ2]
  have hπξ : π ξ2 = ξ2 := by simp [π, ξ2]
  have h0 : (0 : R4 K) = ζ2 * ξ2 := by
    have := congrArg π hqeq
    simpa [hπq, hπζ, hπξ] using this
  exact mul_ne_zero hζ_ne hξ_ne h0.symm

end

end Perm4S2
