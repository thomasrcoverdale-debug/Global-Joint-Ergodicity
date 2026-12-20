import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Projecting a conull event onto a triple of independent arguments.
Regular conditional probabilities provide witnesses without assuming
the image of the event to be Borel. -/
open MeasureTheory Filter ProbabilityTheory
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace Ω] [StandardBorelSpace X]
  [StandardBorelSpace Y] [StandardBorelSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ae_sections {f : Ω → X} (hf : Measurable f)
    {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ x ∂μ.map f, ∃ ω, f ω = x ∧ p ω := by
  haveI : Nonempty Ω := ⟨h.exists.choose⟩
  have hpair : Measurable (fun ω => (f ω,ω)) := hf.prodMk measurable_id
  let ν := μ.map (fun ω => (f ω,ω))
  have eq : ν.fst = μ.map f := by
    unfold ν Measure.fst
    rw [Measure.map_map measurable_fst hpair]
    rfl
  have evt : ∀ᵐ t ∂ν, f t.2 = t.1 := by
    have hm := measurable_embeddingReal X
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable ?_).mpr
    · exact Eventually.of_forall fun _ => rfl
    · have hh := measurableSet_eq_fun (hm.comp (hf.comp (measurable_snd (α := X))))
        (hm.comp measurable_fst)
      simpa only [Function.comp_def,(measurableEmbedding_embeddingReal X).injective.eq_iff] using hh
  have ep : ∀ᵐ t ∂ν, p t.2 := by
    have hh : ν.snd = μ := by
      unfold ν Measure.snd
      rw [Measure.map_map measurable_snd hpair]
      exact Measure.map_id
    have h' : ∀ᵐ ω ∂ν.snd, p ω := by rw [hh]; exact h
    exact ae_of_ae_map measurable_snd.aemeasurable h'
  have ha := evt.and ep
  rw [← ν.disintegrate ν.condKernel] at ha
  rw [← eq]
  exact (Measure.ae_ae_of_ae_compProd ha).mono fun _ hω => hω.exists

theorem triple {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    {α : Measure X} {β : Measure Y} {γ : Measure Z} [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ]
    (ind : μ.map (fun ω => (x ω, y ω, z ω)) = α.prod (β.prod γ))
    {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ a ∂α, ∀ᵐ b ∂β, ∀ᵐ c ∂γ, ∃ ω, x ω = a ∧ y ω = b ∧ z ω = c ∧ p ω := by
  have hs := ae_sections (hx.prodMk (hy.prodMk hz)) h
  rw [ind] at hs
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with a ha
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with b hb
  filter_upwards [hb] with c hc
  obtain ⟨ω,he,hp⟩ := hc
  simp only [Prod.mk.injEq] at he
  exact ⟨ω,he.1,he.2.1,he.2.2,hp⟩

end Dynamics.JointRotation.Plane
