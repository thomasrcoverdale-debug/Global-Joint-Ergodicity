import Dynamics.SixthAuditSwap
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared.Edge
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1536

variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Measure X} {β : Measure Y} {δ : Measure I}
  [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure δ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
  (hx : MeasurePreserving x μ α) (hi : MeasurePreserving i μ δ)
  (hy : MeasurePreserving y μ β)
  (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)
  (ind : μ.map (fun z => (i z,y z)) = δ.prod β)

include hx hi hy law ind in
theorem drop [SecondCountableTopology (Lp ℂ 2 β)]
    (M : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 β →L[ℂ] Lp ℂ 2 δ)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (i ω)) * (cellValue f (x ω) * cellValue g (y ω)) ∂μ)
    (f : Lp ℂ 2 α) (g : Lp ℂ 2 β) :
    M f (active (μ.map i) (fun t => (F.op t)†) g) = M f g := by
  obtain ⟨u,eu⟩ := star_vector f
  apply ext_inner_left ℂ
  intro w
  obtain ⟨w',ew⟩ := star_vector w
  have eval (v : Lp ℂ 2 β) :
      ⟪w,M f v⟫_ℂ = ∫ t, w' t * ⟪u,F.op t v⟫_ℂ ∂δ := by
    rw [test,← F.triple hx hi hy law ind]
    apply integral_congr_ae
    filter_upwards [hi.quasiMeasurePreserving.ae_eq ew, hx.quasiMeasurePreserving.ae_eq eu,
      hy.quasiMeasurePreserving.ae_eq (cellValue_ae v)] with ω h k a
    simp only [Function.comp_apply] at h k a
    rw [h,k,a,RCLike.inner_apply,starRingEnd_self_apply,mul_comm (v _)]
  rw [eval,eval]
  apply integral_congr_ae
  have sp := spans_active (μ.map i) (fun t => (F.op t)†)
  have fix := sp.fixes
  rw [hi.map_eq] at fix
  filter_upwards [fix] with t ht
  have e := congrArg (fun T => T†) ht
  simp only [adjoint_comp,adjoint_adjoint] at e
  have sym := sp.symm
  rw [hi.map_eq] at sym
  rw [sym] at e
  rw [hi.map_eq,← comp_apply,e]

end Dynamics.JointRotation.Plane.Shared.Edge
