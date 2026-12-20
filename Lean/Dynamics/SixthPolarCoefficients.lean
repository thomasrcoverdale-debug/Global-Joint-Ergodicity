import Dynamics.SixthPolarCross

/-! # Matrix coefficients of a compressed edge
The ambient projection and the projection on a common subspace agree.
These formulas identify the first-edge coefficients used in the
one-input contraction argument. -/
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

theorem projection (hp : P† = P) (hq : Q† = Q) (pp : P ∘L P = P) (qq : Q ∘L Q = Q)
    (comm : P ∘L Q = Q ∘L P) (u : U) :
    ((meet P Q).orthogonalProjection u : U) = P (Q u) := by
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · apply (mem_meet _).mpr
    exact ⟨DFunLike.congr_fun pp (Q u),
      (DFunLike.congr_fun comm.symm (Q u)).trans (congrArg P (DFunLike.congr_fun qq u))⟩
  · intro w hw
    obtain ⟨p,q⟩ := (mem_meet _).mp hw
    rw [inner_sub_left,← adjoint_inner_right,hp,p,← adjoint_inner_right,hq,q,sub_self]

theorem projection_map (hp : P† = P) (hq : Q† = Q) (pp : P ∘L P = P) (qq : Q ∘L Q = Q)
    (comm : P ∘L Q = Q ∘L P) :
    (meet P Q).subtypeL ∘L (meet P Q).orthogonalProjection = P ∘L Q :=
  ContinuousLinearMap.ext (projection hp hq pp qq comm)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → V →L[ℂ] U}

/-- Intertwining either side and then compressing the edge has the
same action as the projection onto the other active space. -/
theorem compress (hf : Spans μ F P) (hr : Spans μ (fun x => (F x)†) R)
    (hq : Q† = Q) (hs : S† = S) (qq : Q ∘L Q = Q) (ss : S ∘L S = S)
    (inter : ∀ᵐ i ∂μ, Q ∘L F i = F i ∘L S) :
    ∀ᵐ i ∂μ, ∀ v, (cut (meet P Q) (meet R S) (F i)
      ((meet R S).orthogonalProjection v) : U) = Q (F i v) := by
  have comm := hf.commute hq inter
  have inter' : ∀ᵐ i ∂μ, S ∘L (F i)† = (F i)† ∘L Q := by
    filter_upwards [inter] with i hi
    simpa only [adjoint_comp,hq,hs] using congrArg adjoint hi.symm
  have comm' := hr.commute hs inter'
  filter_upwards [hf.fixes,hr.fixes,inter] with i hi ri it
  have r : F i ∘L R = F i := by
    simpa only [adjoint_comp,adjoint_adjoint,hr.symm] using congrArg adjoint ri
  intro v
  change ((meet P Q).orthogonalProjection (F i ((meet R S).orthogonalProjection v)) : U) = _
  rw [projection hf.symm hq hf.idem qq comm,projection hr.symm hs hr.idem ss comm']
  have e₁ : F i (R (S v)) = F i (S v) := DFunLike.congr_fun r (S v)
  have e₂ : Q (F i v) = F i (S v) := DFunLike.congr_fun it v
  have e₃ : Q (Q (F i v)) = Q (F i v) := DFunLike.congr_fun qq (F i v)
  rw [e₁,← e₂,e₃]
  exact (DFunLike.congr_fun comm (F i v)).trans (congrArg Q (DFunLike.congr_fun hi v))

theorem coefficients (hf : Spans μ F P) (hr : Spans μ (fun x => (F x)†) R)
    (hq : Q† = Q) (hs : S† = S) (qq : Q ∘L Q = Q) (ss : S ∘L S = S)
    (inter : ∀ᵐ i ∂μ, Q ∘L F i = F i ∘L S) :
    ∀ᵐ i ∂μ, ∀ u v, @inner ℂ _ _ u (Q (F i v)) =
      @inner ℂ _ _ ((meet P Q).orthogonalProjection u)
        (cut (meet P Q) (meet R S) (F i) ((meet R S).orthogonalProjection v)) := by
  filter_upwards [compress hf hr hq hs qq ss inter] with i hi
  intro u v
  rw [← hi v,← (meet P Q).adjoint_subtypeL,adjoint_inner_left]
  rfl

end Dynamics.JointRotation.Plane.Cut
