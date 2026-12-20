import Dynamics.SixthPolarCoefficients

/-! # Compression and the action of the ambient projections -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
variable {U V W L : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

variable {P Q : U →L[ℂ] U} {R S : V →L[ℂ] V}
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → V →L[ℂ] U}

theorem meet_control (hf : Spans μ F P) (hr : Spans μ (fun x => (F x)†) R)
    (hq : Q† = Q) (hs : S† = S) (ss : S ∘L S = S)
    (inter : ∀ᵐ i ∂μ, Q ∘L F i = F i ∘L S) :
    (∀ᵐ i ∂μ, ∀ v ∈ meet R S, F i v ∈ meet P Q) ∧
    ∀ v, ((meet R S).orthogonalProjection v : V) = R (S v) := by
  constructor
  · filter_upwards [hf.fixes,inter] with i hi e
    intro v hv
    obtain ⟨_,s⟩ := (mem_meet _).mp hv
    exact (mem_meet _).mpr ⟨DFunLike.congr_fun hi v,
      (DFunLike.congr_fun e v).trans (congrArg (F i) s)⟩
  · have inter' : ∀ᵐ i ∂μ, S ∘L (F i)† = (F i)† ∘L Q := by
      filter_upwards [inter] with i hi
      simpa only [adjoint_comp,hq,hs] using congrArg adjoint hi.symm
    exact projection hr.symm hs hr.idem ss (hr.commute hs inter')

end Dynamics.JointRotation.Plane.Cut
