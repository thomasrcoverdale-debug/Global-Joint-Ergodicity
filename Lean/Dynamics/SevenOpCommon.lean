import Dynamics.SevenOp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The common projection from independent scalar tests -/
open MeasureTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct
noncomputable section
namespace Dynamics.Joint.Support

variable {H X I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {A : I → X → H →L[ℂ] H} {Q P M N : H →L[ℂ] H}

/-- Both initial and final projections equal Q. -/
structure Shared (Q M : H →L[ℂ] H) : Prop where
  left : Q * M = M
  right : M * Q = M
  initial : M† * M = Q
  final : M * M† = Q

theorem Shared.adj (h : Shared Q M) (symm : Q† = Q) : Shared Q (M†) := by
  refine ⟨?_,?_,?_,?_⟩
  · have e : (M ∘L Q)† = M† := congrArg adjoint h.right
    rw [adjoint_comp,symm] at e
    exact e
  · have e : (Q ∘L M)† = M† := congrArg adjoint h.left
    rw [adjoint_comp,symm] at e
    exact e
  · rw [adjoint_adjoint,h.final]
  · rw [adjoint_adjoint,h.initial]

theorem Shared.norm (h : Shared Q M) (v : H) (hv : Q v = v) : ‖M v‖ = ‖v‖ := by
  rw [apply_norm_eq_sqrt_inner_adjoint_left]
  change Real.sqrt (RCLike.re ⟪(M† * M) v, v⟫_ℂ) = _
  rw [h.initial,hv,inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- No topology on the operator ball occurs in this common projection. -/
theorem projection [Countable I] [SecondCountableTopology H] (i₀ : I)
    (h : SquareTests μ A) (rev : I → I)
    (symm : ∀ᵐ t ∂μ, ∀ i, (A i t)† = A (rev i) t) :
    ∃ (S : Set (H →L[ℂ] H)) (Q : H →L[ℂ] H),
      (∀ᵐ t ∂μ, ∀ i, A i t ∈ S) ∧ Laws S adjoint ∧
      Q† = Q ∧ Q * Q = Q ∧ ∀ M ∈ S, Shared Q M := by
  obtain ⟨S,law,ae⟩ := square_laws h rev symm
  obtain ⟨t,ht⟩ := ae.exists
  let R := A i₀ t
  have hr : R ∈ S := ht _
  refine ⟨S,R† * R,ae,law,?_,law.projection hr,?_⟩
  · change (R† ∘L R)† = R† ∘L R
    rw [adjoint_comp,adjoint_adjoint]
  · intro M hm
    exact ⟨law.source_left hm hr,law.source_right hm hr,
      law.common hm hr,(law.normal hm).symm.trans (law.common hm hr)⟩

/-- Weak averaging suffices to identify all action on the range of P. -/
def Mean (μ : Measure X) (B : X → H →L[ℂ] H) (P : H →L[ℂ] H) : Prop :=
  ∀ v w, ⟪P v,w⟫_ℂ = ∫ x, ⟪B x v,w⟫_ℂ ∂μ

variable {B : X → H →L[ℂ] H}

omit [IsProbabilityMeasure μ] in
theorem Mean.sides (avg : Mean μ B P) (symm : Q† = Q)
    (ae : ∀ᵐ x ∂μ, Shared Q (B x)) :
    (∀ v, Q (P v) = P v) ∧ ∀ v, P (Q v) = P v := by
  constructor
  · intro v
    apply ext_inner_right ℂ
    intro w
    rw [← adjoint_inner_right,symm,avg v (Q w),avg v w]
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    rw [← symm,adjoint_inner_right]
    have e : Q (B x v) = B x v := DFunLike.congr_fun hx.left v
    rw [e]
  · intro v
    apply ext_inner_right ℂ
    intro w
    rw [avg,avg]
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    rw [show B x (Q v) = B x v from DFunLike.congr_fun hx.right v]

omit [IsProbabilityMeasure μ] in
theorem Mean.comm (avg : Mean μ B P) (ae : ∀ᵐ x ∂μ, M * B x = B x * M) :
    ∀ v, M (P v) = P (M v) := by
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [← adjoint_inner_right,avg,avg]
  apply integral_congr_ae
  filter_upwards [ae] with x hx
  rw [adjoint_inner_right,show M (B x v) = B x (M v) from DFunLike.congr_fun hx v]

end Dynamics.Joint.Support
