import Perm4.Bridge43
import Perm4.S2.Prop44_Full

namespace Perm4.BridgeVk

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

/-- Variable map from `R8 K` to `R6 K` corresponding to swapping coordinate `k` with `3`
    and setting `x_k = y_k = 0`. -/
def varMapVk (K : Type*) [Field K] (k : Fin 4) (m : Fin 8) : Perm4S2.R6 K :=
  if hm : m.val < 4 then
    let i' : Fin 4 := Equiv.swap k (3 : Fin 4) ⟨m.val, hm⟩
    if h3 : i'.val < 3 then MvPolynomial.X ⟨i'.val, by omega⟩ else 0
  else
    let j' : Fin 4 := Equiv.swap k (3 : Fin 4) ⟨m.val - 4, by omega⟩
    if h3 : j'.val < 3 then MvPolynomial.X ⟨j'.val + 3, by omega⟩ else 0

/-- Ring homomorphism `R8 K →+* R6 K` restricting to `V_k` and permuting `k ↔ 3`. -/
def phiVk (K : Type*) [Field K] (k : Fin 4) : Perm4S2.R8 K →+* Perm4S2.R6 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (varMapVk K k)

lemma phiVk_C {K : Type*} [Field K] (k : Fin 4) (c : K) :
    phiVk K k (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂_C _ _ _

lemma phiVk_X {K : Type*} [Field K] (k : Fin 4) (m : Fin 8) :
    phiVk K k (MvPolynomial.X m) = varMapVk K k m :=
  MvPolynomial.eval₂_X _ _ _

/-- Point embedding `Fin 6 → K` into `V_k ⊆ Fin 8 → K`. -/
def embedVk {K : Type*} [Field K] (k : Fin 4) (u : Fin 6 → K) : Fin 8 → K :=
  fun m => MvPolynomial.eval u (varMapVk K k m)

lemma embedVk_splitX_k {K : Type*} [Field K] (k : Fin 4) (u : Fin 6 → K) :
    Perm4S2.splitX (embedVk k u) k = 0 := by
  simp [Perm4S2.splitX, embedVk, varMapVk]

lemma embedVk_splitY_k {K : Type*} [Field K] (k : Fin 4) (u : Fin 6 → K) :
    Perm4S2.splitY (embedVk k u) k = 0 := by
  simp [Perm4S2.splitY, embedVk, varMapVk]

lemma eval_phiVk {K : Type*} [Field K] (k : Fin 4) (u : Fin 6 → K) (p : Perm4S2.R8 K) :
    MvPolynomial.eval u (phiVk K k p) = MvPolynomial.eval (embedVk k u) p := by
  change MvPolynomial.eval u (MvPolynomial.eval₂ MvPolynomial.C (varMapVk K k) p) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K := by
    ext c; simp
  rw [hcomp, MvPolynomial.eval₂_id]
  rfl

lemma varMapVk_isHomogeneous1 (K : Type*) [Field K] (k : Fin 4) (m : Fin 8) :
    (varMapVk K k m).IsHomogeneous 1 := by
  dsimp only [varMapVk]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma phiVk_isHomogeneous1 {K : Type*} [Field K] (k : Fin 4)
    {p : Perm4S2.R8 K} (hp : p.IsHomogeneous 1) :
    (phiVk K k p).IsHomogeneous 1 := by
  have hlin : p = (Perm4.Bridge32ToThmC.ofHomog1 p).toPoly :=
    (Perm4.Bridge32ToThmC.ofHomog1_toPoly hp).symm
  rw [hlin]
  dsimp only [Perm4TheoremC.LinearForm8.toPoly, Perm4TheoremC.X8, Perm4TheoremC.Y8]
  simp only [map_add, map_sum, map_mul, phiVk_C, phiVk_X]
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    simpa using (MvPolynomial.isHomogeneous_C (σ := Fin 6)
      ((Perm4.Bridge32ToThmC.ofHomog1 p).α i)).mul
      (varMapVk_isHomogeneous1 K k ⟨i.val, by omega⟩)
  · apply MvPolynomial.IsHomogeneous.sum
    intro j _
    simpa using (MvPolynomial.isHomogeneous_C (σ := Fin 6)
      ((Perm4.Bridge32ToThmC.ofHomog1 p).β j)).mul
      (varMapVk_isHomogeneous1 K k ⟨j.val + 4, by omega⟩)

lemma TMat_submatrix_map_phiVk {K : Type*} [Field K] (k : Fin 4) :
    ((Perm4S2.TMat K).submatrix (Equiv.swap k (3 : Fin 4)) (Equiv.swap k (3 : Fin 4))).map
      (phiVk K k) = Perm4S2.TMat_V4 K := by
  apply Matrix.ext
  intro i j
  change phiVk K k (Perm4S2.TMat K (Equiv.swap k 3 i) (Equiv.swap k 3 j)) = Perm4S2.TMat_V4 K i j
  have hcp2 : ∀ h, Fin.castPred (2 : Fin 4) h = (2 : Fin 3) := fun _ => rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (simp [Perm4S2.TMat, Perm4S2.TMat_V4, Perm4S2.wVec,
           Perm4S2.x1, Perm4S2.x2, Perm4S2.x3, Perm4S2.x4,
           Perm4S2.y1, Perm4S2.y2, Perm4S2.y3, Perm4S2.y4,
           Perm4S2.x1_6, Perm4S2.x2_6, Perm4S2.x3_6,
           Perm4S2.y1_6, Perm4S2.y2_6, Perm4S2.y3_6,
           map_add, map_mul, map_zero, phiVk_X, varMapVk,
           Matrix.fromBlocks, finSumFinEquiv, Fin.addCases,
           Equiv.swap_apply_def, hcp2]; try ring)

/-- Type 1 (`V_k`) branch: if `{ℓ₀ = μ₀ = 0}` contains `V_k = {x_k = y_k = 0}`,
    then `NormalForm5` gives a width-5 homogeneous factorization of `T|_{V_4}`,
    contradicting `gap2_V4_no_width5`. -/
theorem false_of_contains_Vk {K : Type*} [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (k : Fin 4)
    (hVk : ∀ v : Fin 8 → K,
      (Perm4S2.splitX v k = 0 ∧ Perm4S2.splitY v k = 0) →
      MvPolynomial.eval v N.ℓ₀ = 0 ∧ MvPolynomial.eval v N.μ₀ = 0) :
    False := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap k (3 : Fin 4)
  let A' : Matrix (Fin 4) (Fin 5) (Perm4S2.R6 K) := (N.A₀.submatrix σ id).map (phiVk K k)
  let B' : Matrix (Fin 5) (Fin 4) (Perm4S2.R6 K) := (N.B₀.submatrix id σ).map (phiVk K k)
  have hA'1 : ∀ i r, (A' i r).IsHomogeneous 1 := fun i r =>
    phiVk_isHomogeneous1 k (hA0 (σ i) r)
  have hB'1 : ∀ r l, (B' r l).IsHomogeneous 1 := fun r l =>
    phiVk_isHomogeneous1 k (hB0 r (σ l))
  have hAB' : A' * B' = Perm4S2.TMat_V4 K := by
    apply Matrix.ext
    intro i j
    apply MvPolynomial.funext
    intro u
    have hvu := hVk (embedVk k u) ⟨embedVk_splitX_k k u, embedVk_splitY_k k u⟩
    have hT := congrFun (congrFun
      (Perm4.Bridge43.eval_A0_mul_B0_eq_TMat N h hℓ hμ (embedVk k u) hvu.1 hvu.2)
      (σ i)) (σ j)
    have hL : MvPolynomial.eval u ((A' * B') i j) =
        (N.A₀.map (MvPolynomial.eval (embedVk k u)) *
          N.B₀.map (MvPolynomial.eval (embedVk k u))) (σ i) (σ j) := by
      simp [A', B', Matrix.mul_apply, map_sum, map_mul, eval_phiVk]
    have hR : MvPolynomial.eval u (Perm4S2.TMat_V4 K i j) =
        ((Perm4S2.TMat K).map (MvPolynomial.eval (embedVk k u))) (σ i) (σ j) := by
      rw [← TMat_submatrix_map_phiVk (K := K) k]
      simp [σ, eval_phiVk]
    rw [hL, hR]
    exact hT
  exact Perm4S2.gap2_V4_no_width5 h2 A' B' hA'1 hB'1 hAB'

end

end Perm4.BridgeVk
