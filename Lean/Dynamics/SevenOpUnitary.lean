import Dynamics.SevenOpCommon

/-! # Completing transitions on the orthogonal complement
The map M + (1 - Q) is unitary on the original space. Thus no choice
of a measurable Hilbert subspace is required for transporting names. -/
open MeasureTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct
noncomputable section
namespace Dynamics.Joint.Support

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q M N : H →L[ℂ] H}

omit [CompleteSpace H] in
def complete (Q M : H →L[ℂ] H) := M + (1 - Q)

omit [CompleteSpace H] in
theorem complete_fixed (M : H →L[ℂ] H) (v : H) (hv : Q v = v) :
    complete Q M v = M v := by
  change M v + (v - Q v) = M v
  rw [hv,sub_self,add_zero]

theorem complete_adj (M : H →L[ℂ] H) (symm : Q† = Q) :
    (complete Q M)† = complete Q (M†) := by
  have one : adjoint (1 : H →L[ℂ] H) = 1 := adjoint_id
  simp only [complete,map_add,map_sub,symm,one]

omit [CompleteSpace H] in
private theorem expanded (a : M * Q = M) (b : Q * N = N) (idp : Q * Q = Q) :
    complete Q M * complete Q N = M * N + (1 - Q) := by
  simp only [complete,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,a,b,idp,sub_self,
    add_zero,zero_add,sub_zero,add_sub_cancel_left]

theorem complete_comm (m : Shared Q M) (n : Shared Q N) (idp : Q * Q = Q)
    (comm : M * N = N * M) :
    complete Q M * complete Q N = complete Q N * complete Q M := by
  rw [expanded m.right n.left idp,expanded n.right m.left idp,comm]

omit [CompleteSpace H] in
theorem complete_external (V : H →L[ℂ] H)
    (cm : V * M = M * V) (cq : V * Q = Q * V) :
    V * complete Q M = complete Q M * V := by
  simp only [complete,mul_add,add_mul,mul_sub,sub_mul,cm,cq,one_mul,mul_one]

theorem complete_unitary (m : Shared Q M) (symm : Q† = Q) (idp : Q * Q = Q) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ v, U v = complete Q M v := by
  let T := complete Q M
  have n : Shared Q (M†) := m.adj symm
  have init : T† * T = 1 := by
    rw [show T = complete Q M from rfl,complete_adj M symm,expanded n.right m.left idp,m.initial,
      add_sub_cancel]
  have final : T * T† = 1 := by
    rw [show T = complete Q M from rfl,complete_adj M symm,expanded m.right n.left idp,m.final,
      add_sub_cancel]
  have iso : ∀ v, ‖T v‖ = ‖v‖ := by
    intro v
    rw [apply_norm_eq_sqrt_inner_adjoint_left]
    change Real.sqrt (RCLike.re ⟪(T† * T) v,v⟫_ℂ) = _
    rw [init]
    change Real.sqrt (RCLike.re ⟪v,v⟫_ℂ) = _
    rw [inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  let L : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,iso⟩
  have sur : Function.Surjective L := fun v =>
    ⟨(T†) v,DFunLike.congr_fun final v⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L sur,fun _ => rfl⟩

end Dynamics.Joint.Support
