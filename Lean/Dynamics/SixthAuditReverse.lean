import Dynamics.SixthRange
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

def reverse : Edge I β α where
  law := F.law.map Prod.swap
  left t := by
    refine ⟨measurable_fst,?_⟩
    rw [Kernel.map_apply _ measurable_swap,Measure.map_map measurable_fst measurable_swap]
    exact (F.right t).map_eq
  right t := by
    refine ⟨measurable_snd,?_⟩
    rw [Kernel.map_apply _ measurable_swap,Measure.map_map measurable_snd measurable_swap]
    exact (F.left t).map_eq

omit [IsProbabilityMeasure α] [IsProbabilityMeasure β] in
theorem reverse_op (t : I) : F.reverse.op t = (F.op t)† := by
  change F.reverse.op t = (coupling (F.left t) (F.right t))†
  rw [coupling_reverse]
  symm
  apply F.reverse.realize (F.right t) (F.left t)
  exact (Kernel.map_apply _ measurable_swap t).symm

include law in
theorem reverse_law (mx : Measurable x) (mi : Measurable i) (my : Measurable y) :
    μ.map (fun z => (i z,y z,x z)) = μ.map i ⊗ₘ F.reverse.law := by
  haveI := isProbabilityMeasure_map (μ := μ) mi.aemeasurable
  haveI := F.markov
  haveI := F.reverse.markov
  have hm : Measurable (Prod.map (id : I → I) (Prod.swap : X × Y → Y × X)) :=
    measurable_id.prodMap measurable_swap
  have eq : μ.map i ⊗ₘ F.reverse.law = (μ.map i ⊗ₘ F.law).map (Prod.map id Prod.swap) := by
    ext s hs
    rw [Measure.compProd_apply hs,Measure.map_apply hm hs,Measure.compProd_apply (hm hs)]
    apply lintegral_congr
    intro t
    exact Kernel.map_apply' F.law measurable_swap t (measurable_prodMk_left hs)
  rw [eq,← law,Measure.map_map hm (mi.prodMk (mx.prodMk my))]
  rfl

include hx hi hy law in
theorem active_adjoint_eq [SecondCountableTopology (Lp ℂ 2 α)]
    (prod : μ.map (fun z => (i z,x z)) = δ.prod α)
    (M : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 α →L[ℂ] Lp ℂ 2 β)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (y ω)) * (cellValue f (i ω) * cellValue g (x ω)) ∂μ) :
    active (μ.map i) (fun t => (F.op t)†) =
      lineProj (Set.range fun q : Lp ℂ 2 δ × Lp ℂ 2 α => M q.1 q.2) := by
  rw [show (fun t => (F.op t)†) = F.reverse.op from (funext F.reverse_op).symm]
  exact F.reverse.active_eq hy hi hx
    (F.reverse_law law hx.measurable hi.measurable hy.measurable) prod M test

end Dynamics.JointRotation.Plane.Shared.Edge
