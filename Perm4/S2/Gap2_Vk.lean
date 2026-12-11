import Mathlib
import Perm4.S1.PartA_Case1_V4

open Matrix

namespace Perm4S2

noncomputable section

variable (K : Type*) [Field K]

/-- Six-variable coordinate ring K[x₁, x₂, x₃, y₁, y₂, y₃] on V₄ = {x₄ = y₄ = 0}. -/
abbrev R6 := MvPolynomial (Fin 6) K

def x1_6 : R6 K := MvPolynomial.X 0
def x2_6 : R6 K := MvPolynomial.X 1
def x3_6 : R6 K := MvPolynomial.X 2
def y1_6 : R6 K := MvPolynomial.X 3
def y2_6 : R6 K := MvPolynomial.X 4
def y3_6 : R6 K := MvPolynomial.X 5

/-- The vector w = (x₂ y₃ + x₃ y₂, x₁ y₃ + x₃ y₁, x₁ y₂ + x₂ y₁) on V₄. -/
def wVec : Fin 3 → R6 K
  | 0 => x2_6 K * y3_6 K + x3_6 K * y2_6 K
  | 1 => x1_6 K * y3_6 K + x3_6 K * y1_6 K
  | 2 => x1_6 K * y2_6 K + x2_6 K * y1_6 K

lemma wVec_eq_wV4 : wVec K = Perm4TheoremC.wV4 K := by
  funext i
  fin_cases i <;> rfl

/-- Block form of T|_{V₄} = [[0_{3×3}, w], [w^T, 0]]. -/
def TMat_V4 : Matrix (Fin 4) (Fin 4) (R6 K) :=
  (Matrix.fromBlocks 0 (Matrix.of (fun i (_ : Fin 1) => wVec K i))
    (Matrix.of (fun (_ : Fin 1) j => wVec K j)) 0).submatrix
    (finSumFinEquiv (m := 3) (n := 1)).symm (finSumFinEquiv (m := 3) (n := 1)).symm

/-- No nonzero degree-0 syzygy c · w = 0 for scalars cᵢ ∈ K. -/
theorem w_no_deg1_syzygy (c0 c1 c2 : K)
    (h : MvPolynomial.C c0 * wVec K 0 +
         MvPolynomial.C c1 * wVec K 1 +
         MvPolynomial.C c2 * wVec K 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hc0 : c0 = 0 := by
    have := congrArg (MvPolynomial.eval (![(0 : K), 1, 0, 0, 0, 1] : Fin 6 → K)) h
    simpa [wVec, x1_6, x2_6, x3_6, y1_6, y2_6, y3_6] using this
  have hc1 : c1 = 0 := by
    have := congrArg (MvPolynomial.eval (![(1 : K), 0, 0, 0, 0, 1] : Fin 6 → K)) h
    simpa [wVec, x1_6, x2_6, x3_6, y1_6, y2_6, y3_6] using this
  have hc2 : c2 = 0 := by
    have := congrArg (MvPolynomial.eval (![(1 : K), 0, 0, 0, 1, 0] : Fin 6 → K)) h
    simpa [wVec, x1_6, x2_6, x3_6, y1_6, y2_6, y3_6] using this
  exact ⟨hc0, hc1, hc2⟩

private lemma linForm6_isHomogeneous_one (a0 a1 a2 a3 a4 a5 : K) :
    (MvPolynomial.C a0 * MvPolynomial.X 0 + MvPolynomial.C a1 * MvPolynomial.X 1 +
     MvPolynomial.C a2 * MvPolynomial.X 2 + MvPolynomial.C a3 * MvPolynomial.X 3 +
     MvPolynomial.C a4 * MvPolynomial.X 4 + MvPolynomial.C a5 * MvPolynomial.X 5 : R6 K).IsHomogeneous 1 := by
  have hterm : ∀ (c : K) (i : Fin 6), (MvPolynomial.C c * MvPolynomial.X i : R6 K).IsHomogeneous 1 := fun c i => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 6) c).mul (MvPolynomial.isHomogeneous_X K i)
  exact (((((hterm a0 0).add (hterm a1 1)).add (hterm a2 2)).add (hterm a3 3)).add (hterm a4 4)).add (hterm a5 5)

/-- In characteristic ≠ 2, every degree-1 syzygy of w vanishes identically
    (hence is trivially of the Koszul form l × w with l = 0). -/
theorem w_deg2_syzygy_koszul (h2 : (2 : K) ≠ 0)
    (a00 a01 a02 a03 a04 a05
     a10 a11 a12 a13 a14 a15
     a20 a21 a22 a23 a24 a25 : K)
    (hsyz :
      (MvPolynomial.C a00 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
       MvPolynomial.C a02 * MvPolynomial.X 2 + MvPolynomial.C a03 * MvPolynomial.X 3 +
       MvPolynomial.C a04 * MvPolynomial.X 4 + MvPolynomial.C a05 * MvPolynomial.X 5) * wVec K 0 +
      (MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a11 * MvPolynomial.X 1 +
       MvPolynomial.C a12 * MvPolynomial.X 2 + MvPolynomial.C a13 * MvPolynomial.X 3 +
       MvPolynomial.C a14 * MvPolynomial.X 4 + MvPolynomial.C a15 * MvPolynomial.X 5) * wVec K 1 +
      (MvPolynomial.C a20 * MvPolynomial.X 0 + MvPolynomial.C a21 * MvPolynomial.X 1 +
       MvPolynomial.C a22 * MvPolynomial.X 2 + MvPolynomial.C a23 * MvPolynomial.X 3 +
       MvPolynomial.C a24 * MvPolynomial.X 4 + MvPolynomial.C a25 * MvPolynomial.X 5) * wVec K 2 = 0) :
    ∃ l0 l1 l2 : K,
      (MvPolynomial.C a00 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
       MvPolynomial.C a02 * MvPolynomial.X 2 + MvPolynomial.C a03 * MvPolynomial.X 3 +
       MvPolynomial.C a04 * MvPolynomial.X 4 + MvPolynomial.C a05 * MvPolynomial.X 5) =
        MvPolynomial.C l1 * wVec K 2 - MvPolynomial.C l2 * wVec K 1 ∧
      (MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a11 * MvPolynomial.X 1 +
       MvPolynomial.C a12 * MvPolynomial.X 2 + MvPolynomial.C a13 * MvPolynomial.X 3 +
       MvPolynomial.C a14 * MvPolynomial.X 4 + MvPolynomial.C a15 * MvPolynomial.X 5) =
        MvPolynomial.C l2 * wVec K 0 - MvPolynomial.C l0 * wVec K 2 ∧
      (MvPolynomial.C a20 * MvPolynomial.X 0 + MvPolynomial.C a21 * MvPolynomial.X 1 +
       MvPolynomial.C a22 * MvPolynomial.X 2 + MvPolynomial.C a23 * MvPolynomial.X 3 +
       MvPolynomial.C a24 * MvPolynomial.X 4 + MvPolynomial.C a25 * MvPolynomial.X 5) =
        MvPolynomial.C l0 * wVec K 1 - MvPolynomial.C l1 * wVec K 0 := by
  let ℓ : Fin 3 → R6 K :=
    ![MvPolynomial.C a00 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
      MvPolynomial.C a02 * MvPolynomial.X 2 + MvPolynomial.C a03 * MvPolynomial.X 3 +
      MvPolynomial.C a04 * MvPolynomial.X 4 + MvPolynomial.C a05 * MvPolynomial.X 5,
      MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a11 * MvPolynomial.X 1 +
      MvPolynomial.C a12 * MvPolynomial.X 2 + MvPolynomial.C a13 * MvPolynomial.X 3 +
      MvPolynomial.C a14 * MvPolynomial.X 4 + MvPolynomial.C a15 * MvPolynomial.X 5,
      MvPolynomial.C a20 * MvPolynomial.X 0 + MvPolynomial.C a21 * MvPolynomial.X 1 +
      MvPolynomial.C a22 * MvPolynomial.X 2 + MvPolynomial.C a23 * MvPolynomial.X 3 +
      MvPolynomial.C a24 * MvPolynomial.X 4 + MvPolynomial.C a25 * MvPolynomial.X 5]
  have hℓ1 : ∀ i, (ℓ i).IsHomogeneous 1 := by
    intro i; fin_cases i <;> exact linForm6_isHomogeneous_one K _ _ _ _ _ _
  have hdot : dotProduct ℓ (Perm4TheoremC.wV4 K) = 0 := by
    rw [← wVec_eq_wV4 K]
    simpa [dotProduct, Fin.sum_univ_three, ℓ] using hsyz
  have hℓ0 : ℓ = 0 := Perm4TheoremC.V4_w_syz1 h2 ℓ hℓ1 hdot
  refine ⟨0, 0, 0, ?_, ?_, ?_⟩
  · simpa [ℓ] using congrFun hℓ0 0
  · simpa [ℓ] using congrFun hℓ0 1
  · simpa [ℓ] using congrFun hℓ0 2

/-- In characteristic ≠ 2, every homogeneous degree-2 syzygy of w is a K-linear combination
    of the Koszul syzygies c = κ × w. -/
theorem w_deg2_homog_syzygy_koszul (h2 : (2 : K) ≠ 0)
    (c : Fin 3 → R6 K) (hc2 : ∀ i, (c i).IsHomogeneous 2)
    (hsyz : c ⬝ᵥ wVec K = 0) :
    ∃ κ : Fin 3 → K, c = Perm4TheoremC.cross3 (fun i => MvPolynomial.C (κ i)) (wVec K) := by
  rw [wVec_eq_wV4 K] at hsyz ⊢
  exact Perm4TheoremC.V4_w_syz2 h2 c hc2 hsyz

/-- If row c of P is a Koszul syzygy of w and P * β = w, then c · (P * β) = 0. -/
theorem koszul_row_kills_w (c : Fin 3 → R6 K) (β : Fin 4 → R6 K)
    (P : Matrix (Fin 3) (Fin 4) (R6 K))
    (hPβ : P *ᵥ β = wVec K) (hc : c ⬝ᵥ wVec K = 0) :
    c ⬝ᵥ (P *ᵥ β) = 0 := by
  rw [hPβ]
  exact hc

/-- Gap 2 rank-nullity obstruction: over a field F, if P : 3×w and Q : w×3 satisfy
    P * Q = 0, rk(P) = 3, and rk(Q) = 3, then w ≥ 6 (so width ≤ 5 is impossible). -/
theorem gap2_rank_obstruction {F : Type*} [Field F] {w : ℕ} (hw : w < 6)
    (P : Matrix (Fin 3) (Fin w) F) (Q : Matrix (Fin w) (Fin 3) F)
    (hPQ : P * Q = 0)
    (hrkP : Module.finrank F (LinearMap.range P.mulVecLin) = 3)
    (hrkQ : Module.finrank F (LinearMap.range Q.mulVecLin) = 3) :
    False := by
  have hle : LinearMap.range Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change P *ᵥ (Q *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
  have hdim_le : Module.finrank F (LinearMap.range Q.mulVecLin) ≤
                 Module.finrank F (LinearMap.ker P.mulVecLin) :=
    Submodule.finrank_mono hle
  have hdim : Module.finrank F (Fin w → F) = w := by simp
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [hdim] at hrn
  omega

end

end Perm4S2
