import Dynamics.SixthAuditReverse
import Dynamics.NextStationary

/-! # Active projections do not depend on which input indexes an edge
The same contraction determines both active spaces even for two
independently chosen disintegrations of the three-cell marginal. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1536

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Edge.active_eq_first {I X Y : Type} [MeasurableSpace I] [MeasurableSpace X]
    [MeasurableSpace Y] {α : Measure X} {β : Measure Y} {δ : Measure I}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure δ]
    [SecondCountableTopology (Lp ℂ 2 β)]
    {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
    (hx : MeasurePreserving x μ α) (hi : MeasurePreserving i μ δ)
    (hy : MeasurePreserving y μ β)
    (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)
    (ind : μ.map (fun z => (y z,i z)) = β.prod δ)
    (M : Lp ℂ 2 β →L[ℂ] Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 α)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (x ω)) * (cellValue f (y ω) * cellValue g (i ω)) ∂μ) :
    active (μ.map i) F.op =
      lineProj (Set.range fun q : Lp ℂ 2 β × Lp ℂ 2 δ => M q.1 q.2) := by
  have swap : μ.map (fun z => (i z,y z)) = δ.prod β := by
    rw [← Measure.prod_swap,← ind,Measure.map_map measurable_swap
      (hy.measurable.prodMk hi.measurable)]
    rfl
  refine (F.active_eq hx hi hy law swap M.flip ?_).trans ?_
  · intro a b w
    rw [flip_apply,test]
    exact integral_congr_ae (ae_of_all _ fun _ => congrArg _ (mul_comm _ _))
  congr 1
  ext u
  constructor
  · rintro ⟨⟨f,g⟩,rfl⟩
    exact ⟨(g,f),rfl⟩
  · rintro ⟨⟨f,g⟩,rfl⟩
    exact ⟨(g,f),rfl⟩

theorem active_reorder {D Y T : Type} [MeasurableSpace D] [MeasurableSpace Y]
    [MeasurableSpace T] {d : Ω → D} {y : Ω → Y} {t : Ω → T}
    [SecondCountableTopology (Lp ℂ 2 (μ.map d))]
    [SecondCountableTopology (Lp ℂ 2 (μ.map t))]
    (N' : Edge T (μ.map d) (μ.map y)) (N : Edge D (μ.map y) (μ.map t))
    (hd : Measurable d) (hy : Measurable y) (ht : Measurable t)
    (law' : μ.map (fun z => (t z,d z,y z)) = μ.map t ⊗ₘ N'.law)
    (law : μ.map (fun z => (d z,y z,t z)) = μ.map d ⊗ₘ N.law)
    (dt : Stationary.ProductLaw μ d t) :
    active (μ.map t) (fun b => (N'.op b)†) = active (μ.map d) N.op := by
  haveI := isProbabilityMeasure_map (μ := μ) hd.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) ht.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  have pd : MeasurePreserving d μ (μ.map d) := ⟨hd,rfl⟩
  have pt : MeasurePreserving t μ (μ.map t) := ⟨ht,rfl⟩
  have py : MeasurePreserving y μ (μ.map y) := ⟨hy,rfl⟩
  obtain ⟨M,_,test⟩ := cell_contraction pd pt py dt
  rw [show (fun b => (N'.op b)†) = N'.reverse.op from (funext N'.reverse_op).symm]
  exact (N'.reverse.active_eq_first py pt pd
    (N'.reverse_law law' hd ht hy) dt M test).trans (N.active_eq py pd pt law dt M test).symm

end Dynamics.JointRotation.Plane.Shared
