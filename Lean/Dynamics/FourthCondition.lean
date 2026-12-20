import Dynamics.NextStationary
import Dynamics.NextProjection
import Dynamics.AdvanceSquareSelection

/-! Canonical local and joint state kernels. Conditional marginal consistency
is proved from regression stability. A deterministically linked parameter
can use the simpler criterion of recoverability from every single cell. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Stationary Plane.Shared

set_option maxHeartbeats 850000
variable {Y U Q Ω : Type} [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Ω] {η : Measure Y} [IsProbabilityMeasure η] {u : Y → U}
  {ξ : Kernel Q Ω} [IsMarkovKernel ξ] {κ : Kernel U Y} [IsMarkovKernel κ]
  {γ : Measure Ω} [IsProbabilityMeasure γ] {p : Ω → Q} {v : Ω → Y}
  {e : Q → U}

def cells (η : Measure Y) [IsProbabilityMeasure η] [StandardBorelSpace Y] [Nonempty Y]
    (u : Y → U) : Kernel U Y := (η.map fun y => (u y,y)).condKernel

instance cells.markov [StandardBorelSpace Y] [Nonempty Y] :
    IsMarkovKernel (cells η u) := by unfold cells; infer_instance

theorem cells.graph [StandardBorelSpace Y] [Nonempty Y] (hu : Measurable u) :
    GraphLaw η u (cells η u) := GraphLaw.canonical hu

theorem cells.mixture [StandardBorelSpace Y] [Nonempty Y] (hu : Measurable u) :
    η = cells η u ∘ₘ η.map u := by
  haveI := isProbabilityMeasure_map (μ := η) hu.aemeasurable
  rw [← Measure.snd_compProd, ← show η.map (fun y => (u y,y)) = _ from cells.graph hu,
    Measure.snd,Measure.map_map measurable_snd (show Measurable (fun y => (u y,y)) from hu.prodMk measurable_id)]
  exact Measure.map_id.symm

theorem cells.read [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace U]
    (hu : Measurable u) :
    ∀ᵐ t ∂η.map u, ∀ᵐ y ∂cells η u t, u y = t := by
  haveI := isProbabilityMeasure_map (μ := η) hu.aemeasurable
  have H : ∀ᵐ z ∂(η.map u ⊗ₘ cells η u), u z.2 = z.1 := by
    rw [← show η.map (fun y => (u y,y)) = _ from cells.graph hu]
    filter_upwards [Plane.ae_sections (show Measurable (fun y => (u y,y)) from hu.prodMk measurable_id)
      (μ := η) (ae_of_all _ fun _ => trivial)] with z hz
    obtain ⟨y,rfl,_⟩ := hz
    rfl
  exact Measure.ae_ae_of_ae_compProd H

omit [IsProbabilityMeasure η] [IsProbabilityMeasure γ] in
theorem cells.side (hp : Measurable p) (hv : MeasurePreserving v γ η)
    (he : Measurable e) (hu : Measurable u) (eq : ∀ᵐ w ∂γ, u (v w) = e (p w)) :
    MeasurePreserving e (γ.map p) (η.map u) := by
  refine ⟨he,?_⟩
  rw [Measure.map_map he hp,← hv.map_eq,Measure.map_map hu hv.measurable]
  exact Measure.map_congr (EventuallyEq.symm eq)

private theorem mapped_pair (hp : Measurable p) (hv : Measurable v) (g : GraphLaw γ p ξ) :
    γ.map (fun w => (p w,v w)) = γ.map p ⊗ₘ ξ.map v := by
  haveI := isProbabilityMeasure_map (μ := γ) hp.aemeasurable
  haveI := Kernel.IsMarkovKernel.map ξ hv
  have hm : Measurable (Prod.map (id : Q → Q) v) := measurable_id.prodMap hv
  have h : γ.map p ⊗ₘ ξ.map v = (γ.map p ⊗ₘ ξ).map (Prod.map id v) := by
    ext s hs
    rw [Measure.compProd_apply hs,Measure.map_apply hm hs,Measure.compProd_apply (hm hs)]
    apply lintegral_congr
    intro q
    rw [Kernel.map_apply' ξ hv q (measurable_prodMk_left hs)]
    rfl
  rw [h,← show γ.map (fun w => (p w,w)) = _ from g,
    Measure.map_map hm (show Measurable (fun y => (p y,y)) from hp.prodMk measurable_id)]
  rfl

theorem cells.of_given [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
    (hp : Measurable p) (hv : Measurable v) (he : Measurable e)
    (h : Given γ (MeasurableSpace.comap p inferInstance) v (e ∘ p) κ) :
    ∀ᵐ q ∂γ.map p, MeasurePreserving v (cells γ p q) (κ (e q)) := by
  haveI := isProbabilityMeasure_map (μ := γ) hp.aemeasurable
  haveI := Kernel.IsMarkovKernel.map (cells γ p) hv
  have hpair := Given.pair_map hp.comap_le (p := p) (Measurable.of_comap_le le_rfl) hv he
    (ae_of_all _ fun _ => rfl) h
  rw [mapped_pair hp hv (cells.graph hp)] at hpair
  filter_upwards [Kernel.ae_eq_of_compProd_eq hpair] with q hq
  rw [Kernel.map_apply _ hv] at hq
  exact ⟨hv,hq⟩

theorem cells.of_link [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [Nonempty Y]
    (hp : Measurable p) (hv : MeasurePreserving v γ η) (he : Measurable e)
    (hu : Measurable u) (eq : ∀ᵐ w ∂γ, u (v w) = e (p w))
    (link : ∃ f : U → Q, Measurable f ∧ ∀ᵐ w ∂γ, p w = f (u (v w))) :
    ∀ᵐ q ∂γ.map p, MeasurePreserving v (cells γ p q) (cells η u (e q)) := by
  obtain ⟨f,hf,h⟩ := link
  apply cells.of_given hp hv.measurable he
  refine ⟨he.comp (Measurable.of_comap_le le_rfl),?_⟩
  rintro _ ⟨a,ha,rfl⟩ t ht
  have hset : p ⁻¹' a =ᵐ[γ] v ⁻¹' (u ⁻¹' (f ⁻¹' a)) := by
    filter_upwards [h] with w hw
    change (p w ∈ a) = (f (u (v w)) ∈ a)
    rw [hw]
  have hval : (fun w => cells η u (e (p w)) t) =ᵐ[γ] fun w => cells η u (u (v w)) t :=
    eq.mono fun _ hw => by dsimp only; rw [hw]
  have H := congrArg (fun m : Measure (U × Y) => m ((f ⁻¹' a) ×ˢ t))
    (show η.map (fun y => (u y,y)) = _ from cells.graph hu)
  dsimp only at H
  rw [Measure.map_apply (show Measurable (fun y => (u y,y)) from hu.prodMk measurable_id) ((hf ha).prod ht),
    Measure.compProd_apply_prod (hf ha) ht,
    setLIntegral_map (hf ha) ((cells η u).measurable_coe ht) hu] at H
  change _ = ∫⁻ w in p ⁻¹' a, cells η u (e (p w)) t ∂γ
  rw [measure_congr (hset.inter (EventuallyEq.refl _ (v ⁻¹' t))),
    Measure.restrict_congr_set hset,lintegral_congr_ae (ae_restrict_of_ae hval),
    ← Set.preimage_inter, hv.measure_preimage ((hu (hf ha)).inter ht).nullMeasurableSet]
  rw [← setLIntegral_map (hu (hf ha)) (show Measurable (fun y => cells η u (u y) t) from ((cells η u).measurable_coe ht).comp hu) hv.measurable,
    hv.map_eq]
  exact H

end Dynamics.JointRotation.Join
