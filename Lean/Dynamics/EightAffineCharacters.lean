import Dynamics.AdvanceExactGrouped

/-! # Continuous characters from a diagonalized group of translations

The simultaneous eigenvectors distinguish any two distinct operators.
Their eigenvalues are continuous scalar matrix coefficients. -/
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Affine

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1800

variable {K H : Type} [AddCommGroup K] [TopologicalSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem eigen_separation (U : K → H →L[ℂ] H)
    (mul : ∀ x y z, U (x+y) z = U x (U y z))
    (cont : ∀ z, Continuous fun x => U x z)
    {J : Type} (b : HilbertBasis J ℂ H)
    (diag : ∀ x j, ∃ c : ℂ, ‖c‖ = 1 ∧ U x (b j) = c • b j)
    {x y : K} (ne : U x ≠ U y) :
    ∃ m : K → Circle, (Continuous m ∧ ∀ a d, m (a+d) = m a * m d) ∧ m x ≠ m y := by
  choose c norm eig using diag
  have coeff (a : K) (j : J) : ⟪b j,U a (b j)⟫_ℂ = c a j := by
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.1]
    simp
  have prod (a d : K) (j : J) : c (a+d) j = c a j * c d j := by
    rw [← coeff,mul,eig d,map_smul,inner_smul_right,coeff,mul_comm]
  obtain ⟨j,hj⟩ : ∃ j, c x j ≠ c y j := by
    by_contra! eq
    apply ne
    have dense : Dense (↑(Submodule.span ℂ (Set.range b)) : Set H) := by
      intro z
      change z ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
      rw [b.dense_span]
      trivial
    refine ContinuousLinearMap.ext_on dense ?_
    rintro _ ⟨j,rfl⟩
    rw [eig,eig,eq]
  let m (a : K) : Circle := ⟨c a j,mem_sphere_zero_iff_norm.mpr (norm a j)⟩
  refine ⟨m,⟨?_,fun a d => Subtype.ext (prod a d j)⟩,fun h => hj (congrArg Subtype.val h)⟩
  have cm : Continuous fun a => c a j := by
    simp_rw [← coeff]
    exact continuous_const.inner (cont _)
  exact cm.subtype_mk _

end Dynamics.JointRotation.Affine
