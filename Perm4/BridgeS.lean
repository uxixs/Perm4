import Perm4.Bridge43
import Perm4.S2.Prop44_Full
import Perm4.S2.Prop44_Part2

namespace Perm4.BridgeS

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

/-- Permutation of `Fin 4` sending `i ↦ 0` and `j ↦ 1` for `i ≠ j`. -/
def permIJ (i j : Fin 4) (_hij : i ≠ j) : Equiv.Perm (Fin 4) :=
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap i 0
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap (σ₁ j) 1
  σ₁.trans σ₂

lemma permIJ_apply_i (i j : Fin 4) (hij : i ≠ j) :
    permIJ i j hij i = 0 := by
  dsimp only [permIJ, Equiv.trans_apply]
  have hne : Equiv.swap i (0 : Fin 4) j ≠ 0 := by
    intro h
    have : j = i := by
      have := congrArg (Equiv.swap i (0 : Fin 4)) h
      simpa using this
    exact hij this.symm
  rw [Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hne.symm (by decide)

lemma permIJ_apply_j (i j : Fin 4) (hij : i ≠ j) :
    permIJ i j hij j = 1 := by
  dsimp only [permIJ, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

/-- Standard restriction map `Fin 8 → R6S K` for `S = {x₁ = x₂ = 0}`. -/
def stdVarMapS (K : Type*) [Field K] (m : Fin 8) : Perm4S2.R6S K :=
  if m = 0 ∨ m = 1 then 0
  else if m = 2 then MvPolynomial.X 1
  else if m = 3 then MvPolynomial.X 2
  else if m = 4 then MvPolynomial.X 4
  else if m = 5 then MvPolynomial.X 5
  else if m = 6 then MvPolynomial.X 3
  else MvPolynomial.X 0

/-- Variable map `Fin 8 → R6S K` applying `σ` to indices and optionally swapping `x ↔ y`. -/
def varMapS (K : Type*) [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (m : Fin 8) :
    Perm4S2.R6S K :=
  if hm : m.val < 4 then
    let idx := σ ⟨m.val, hm⟩
    if swapXY then stdVarMapS K ⟨idx.val + 4, by omega⟩
    else stdVarMapS K ⟨idx.val, by omega⟩
  else
    let idx := σ ⟨m.val - 4, by omega⟩
    if swapXY then stdVarMapS K ⟨idx.val, by omega⟩
    else stdVarMapS K ⟨idx.val + 4, by omega⟩

/-- Ring homomorphism `R8 K →+* R6S K` restricting to `{x_i = x_j = 0}` or `{y_i = y_j = 0}`. -/
def phiS (K : Type*) [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) :
    Perm4S2.R8 K →+* Perm4S2.R6S K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (varMapS K σ swapXY)

/-- Index map `Fin 8 → Fin 8` behind `varMapS`. -/
def renIdx (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (m : Fin 8) : Fin 8 :=
  if hm : m.val < 4 then
    if swapXY then ⟨(σ ⟨m.val, hm⟩).val + 4, by omega⟩ else ⟨(σ ⟨m.val, hm⟩).val, by omega⟩
  else
    if swapXY then ⟨(σ ⟨m.val - 4, by omega⟩).val, by omega⟩
    else ⟨(σ ⟨m.val - 4, by omega⟩).val + 4, by omega⟩

lemma varMapS_eq (K : Type*) [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (m : Fin 8) :
    varMapS K σ swapXY m = stdVarMapS K (renIdx σ swapXY m) := by
  unfold varMapS renIdx
  by_cases hm : m.val < 4 <;> cases swapXY <;> simp [hm]

lemma renIdx_x (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (c : Fin 4) :
    renIdx σ swapXY ⟨c.val, by omega⟩ =
      if swapXY then ⟨(σ c).val + 4, by omega⟩ else ⟨(σ c).val, by omega⟩ := by
  unfold renIdx
  simp

lemma renIdx_y (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (d : Fin 4) :
    renIdx σ swapXY ⟨d.val + 4, by omega⟩ =
      if swapXY then ⟨(σ d).val, by omega⟩ else ⟨(σ d).val + 4, by omega⟩ := by
  unfold renIdx
  simp


lemma phiS_C {K : Type*} [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (c : K) :
    phiS K σ swapXY (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂_C _ _ _

lemma phiS_X {K : Type*} [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (m : Fin 8) :
    phiS K σ swapXY (MvPolynomial.X m) = varMapS K σ swapXY m :=
  MvPolynomial.eval₂_X _ _ _

/-- Point embedding `Fin 6 → K` into `Fin 8 → K` corresponding to `varMapS`. -/
def embedS {K : Type*} [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) (u : Fin 6 → K) :
    Fin 8 → K :=
  fun m => MvPolynomial.eval u (varMapS K σ swapXY m)

lemma eval_phiS {K : Type*} [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool)
    (u : Fin 6 → K) (p : Perm4S2.R8 K) :
    MvPolynomial.eval u (phiS K σ swapXY p) = MvPolynomial.eval (embedS σ swapXY u) p := by
  change MvPolynomial.eval u (MvPolynomial.eval₂ MvPolynomial.C (varMapS K σ swapXY) p) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K := by
    ext c; simp
  rw [hcomp, MvPolynomial.eval₂_id]
  rfl

lemma stdVarMapS_isHomogeneous1 (K : Type*) [Field K] (m : Fin 8) :
    (stdVarMapS K m).IsHomogeneous 1 := by
  fin_cases m <;>
    simp [stdVarMapS, MvPolynomial.isHomogeneous_X, MvPolynomial.isHomogeneous_zero]

lemma varMapS_isHomogeneous1 (K : Type*) [Field K] (σ : Equiv.Perm (Fin 4))
    (swapXY : Bool) (m : Fin 8) :
    (varMapS K σ swapXY m).IsHomogeneous 1 := by
  rw [varMapS_eq]
  exact stdVarMapS_isHomogeneous1 K _

lemma phiS_isHomogeneous1 {K : Type*} [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool)
    {p : Perm4S2.R8 K} (hp : p.IsHomogeneous 1) :
    (phiS K σ swapXY p).IsHomogeneous 1 := by
  have hlin : p = (Perm4.Bridge32ToThmC.ofHomog1 p).toPoly :=
    (Perm4.Bridge32ToThmC.ofHomog1_toPoly hp).symm
  rw [hlin]
  dsimp only [Perm4TheoremC.LinearForm8.toPoly, Perm4TheoremC.X8, Perm4TheoremC.Y8]
  simp only [map_add, map_sum, map_mul, phiS_C, phiS_X]
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    simpa using (MvPolynomial.isHomogeneous_C (σ := Fin 6)
      ((Perm4.Bridge32ToThmC.ofHomog1 p).α i)).mul
      (varMapS_isHomogeneous1 K σ swapXY ⟨i.val, by omega⟩)
  · apply MvPolynomial.IsHomogeneous.sum
    intro j _
    simpa using (MvPolynomial.isHomogeneous_C (σ := Fin 6)
      ((Perm4.Bridge32ToThmC.ofHomog1 p).β j)).mul
      (varMapS_isHomogeneous1 K σ swapXY ⟨j.val + 4, by omega⟩)

lemma embedS_splitX_eq_zero {K : Type*} [Field K] (i j : Fin 4) (hij : i ≠ j)
    (u : Fin 6 → K) :
    Perm4S2.splitX (embedS (permIJ i j hij) false u) i = 0 ∧
    Perm4S2.splitX (embedS (permIJ i j hij) false u) j = 0 := by
  constructor
  · simp [Perm4S2.splitX, embedS, varMapS, permIJ_apply_i, stdVarMapS]
  · simp [Perm4S2.splitX, embedS, varMapS, permIJ_apply_j, stdVarMapS]

lemma embedS_splitY_eq_zero {K : Type*} [Field K] (i j : Fin 4) (hij : i ≠ j)
    (u : Fin 6 → K) :
    Perm4S2.splitY (embedS (permIJ i j hij) true u) i = 0 ∧
    Perm4S2.splitY (embedS (permIJ i j hij) true u) j = 0 := by
  constructor
  · simp [Perm4S2.splitY, embedS, varMapS, permIJ_apply_i, stdVarMapS]
  · simp [Perm4S2.splitY, embedS, varMapS, permIJ_apply_j, stdVarMapS]

/-- Generic entry formula for `TMat`. -/
lemma TMat_entry (K : Type*) [Field K] (a b : Fin 4) :
    Perm4S2.TMat K a b =
      if a = b then 0
      else ∑ c : Fin 4, ∑ d : Fin 4,
        if c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d then
          MvPolynomial.X ⟨c.val, by omega⟩ * MvPolynomial.X ⟨d.val + 4, by omega⟩
        else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Perm4S2.TMat, Perm4S2.x1, Perm4S2.x2, Perm4S2.x3, Perm4S2.x4,
          Perm4S2.y1, Perm4S2.y2, Perm4S2.y3, Perm4S2.y4, Fin.sum_univ_four] <;>
    ring

lemma cond_perm (σ : Equiv.Perm (Fin 4)) (i j c d : Fin 4) :
    (c ≠ σ.symm i ∧ c ≠ σ.symm j ∧ d ≠ σ.symm i ∧ d ≠ σ.symm j ∧ c ≠ d) ↔
      (σ c ≠ i ∧ σ c ≠ j ∧ σ d ≠ i ∧ σ d ≠ j ∧ σ c ≠ σ d) := by
  simp only [ne_eq, Equiv.eq_symm_apply, EmbeddingLike.apply_eq_iff_eq]

lemma TMat_rename (K : Type*) [Field K] (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) :
    ((Perm4S2.TMat K).submatrix σ.symm σ.symm).map (MvPolynomial.rename (renIdx σ swapXY)) =
      Perm4S2.TMat K := by
  apply Matrix.ext; intro i j
  change MvPolynomial.rename (renIdx σ swapXY) (Perm4S2.TMat K (σ.symm i) (σ.symm j)) =
    Perm4S2.TMat K i j
  rw [TMat_entry K (σ.symm i) (σ.symm j), TMat_entry K i j]
  by_cases hij : i = j
  · subst hij; simp
  have hij' : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  rw [if_neg hij', if_neg hij]
  simp only [map_sum, apply_ite (MvPolynomial.rename (renIdx σ swapXY)), map_mul, rename_X,
    map_zero, renIdx_x, renIdx_y]
  cases swapXY
  · -- no swap: reindex both sums by `σ`
    refine Fintype.sum_equiv σ _ _ (fun c => ?_)
    refine Fintype.sum_equiv σ _ _ (fun d => ?_)
    simp only [Bool.false_eq_true, if_false]
    exact if_congr (cond_perm σ i j c d) rfl rfl
  · -- swap: reindex and exchange the roles of `c` and `d`
    simp only [↓reduceIte]
    conv_rhs => rw [Finset.sum_comm]
    refine Fintype.sum_equiv σ _ _ (fun c => ?_)
    refine Fintype.sum_equiv σ _ _ (fun d => ?_)
    refine if_congr ?_ (mul_comm _ _) rfl
    rw [cond_perm σ i j c d]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h1, h2, Ne.symm h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h1, h2, Ne.symm h5⟩

lemma TMat_submatrix_map_phiS {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin 4)) (swapXY : Bool) :
    ((Perm4S2.TMat K).submatrix σ.symm σ.symm).map (phiS K σ swapXY) = Perm4S2.TMat_S K := by
  have hcomp : phiS K σ swapXY =
      (MvPolynomial.eval₂Hom MvPolynomial.C (stdVarMapS K)).comp
        (MvPolynomial.rename (renIdx σ swapXY)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [phiS]
    · intro m; simp [phiS, varMapS_eq]
  have hT_std : (Perm4S2.TMat K).map (MvPolynomial.eval₂Hom MvPolynomial.C (stdVarMapS K)) =
      Perm4S2.TMat_S K :=
    Perm4S2.TMat_restrict_S_eq K
  rw [hcomp, RingHom.coe_comp, ← Matrix.map_map]
  erw [TMat_rename K σ swapXY]
  exact hT_std

end
end Perm4.BridgeS
