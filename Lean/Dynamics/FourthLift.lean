import Dynamics.FourthBase

/-! Regression stability survives conditioning on any common parameter
which each observed slot already knows up to a null set. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000
variable {Ω Q X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → Q} {y : Ω → Y}
  {v : Ω → X} {e : Y → Z}
open Join
theorem Stable.fibres_of_link (hy : Measurable y) (hv : Measurable v) (he : Measurable e)
    (hp : Measurable p) (link : ∃ a : Y → Q, Measurable a ∧ ∀ᵐ w ∂μ, p w = a (y w))
    (h : Stable μ (MeasurableSpace.comap v inferInstance)
      (MeasurableSpace.comap y inferInstance) (MeasurableSpace.comap (e ∘ y) inferInstance)) :
    ∀ᵐ q ∂μ.map p, Stable (cells μ p q) (MeasurableSpace.comap v inferInstance)
      (MeasurableSpace.comap y inferInstance) (MeasurableSpace.comap (e ∘ y) inferInstance) := by
  obtain ⟨a,ha,eq⟩ := link
  haveI := isProbabilityMeasure_map (μ := μ) hp.aemeasurable
  let r : Q × Ω → Q × Y := Prod.map id y
  let s : Q × Y → Z := e ∘ Prod.snd
  let t : Q × Y → Q × Z := Prod.map id e
  let u : Ω → Q × Y := fun w => (a (y w),y w)
  let b : Ω → Q × Ω := fun w => (p w,w)
  have mb : Measurable b := hp.prodMk measurable_id
  have mr : Measurable r := measurable_id.prodMap hy
  have ms : Measurable s := he.comp measurable_snd
  have mt : Measurable t := measurable_id.prodMap he
  have mu : Measurable[MeasurableSpace.comap y inferInstance] u :=
    (ha.comp (Measurable.of_comap_le le_rfl)).prodMk (Measurable.of_comap_le le_rfl)
  have H := h.given hy.comap_le hv (he.comp (Measurable.of_comap_le le_rfl))
  have pair := H.pair_map hy.comap_le mu hv ms (ae_of_all _ fun _ => rfl)
  let M := μ.map p ⊗ₘ cells μ p
  haveI : IsProbabilityMeasure M := by unfold M; infer_instance
  let L := (μ.map fun w => ((e ∘ y) w,v w)).condKernel
  have rb : (r ∘ b) =ᵐ[μ] u := by
    filter_upwards [eq] with w hw
    exact Prod.ext hw rfl
  have hpair : M.map (fun z => (r z,v z.2)) = M.map r ⊗ₘ L.comap s ms := by
    have g : μ.map b = M := cells.graph hp
    have hm : Measurable (fun z => (r z,v z.2)) := mr.prodMk (hv.comp measurable_snd)
    rw [← g,Measure.map_map hm mb,Measure.map_map mr mb,Measure.map_congr rb,← pair]
    exact Measure.map_congr (rb.prodMk (EventuallyEq.refl _ v))
  have G := given_of_pair mr (hv.comp measurable_snd) ms hpair
  have G' : Given M (MeasurableSpace.comap r inferInstance) (v ∘ Prod.snd)
      (t ∘ r) (L.comap Prod.snd measurable_snd) := by
    exact ⟨mt.comp (Measurable.of_comap_le le_rfl),G.2⟩
  have result := Stable.fibres (ρ := μ.map p) (κ := cells μ p) measurable_id hy hv he
    (G'.stable mr.comap_le (hv.comp measurable_snd))
  simpa only [Measure.map_id] using result
end Dynamics.JointRotation.Plane.Shared

namespace Dynamics.JointRotation.Join
open Plane.Shared Plane.Stationary
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {K Y I Z : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace K] [Nonempty K] [StandardBorelSpace Y]
  [Nonempty Y] {m : Measure K} [IsProbabilityMeasure m]
  {η : Measure Y} [IsProbabilityMeasure η] {x : Y → K} {d : K → ℕ → Bool}
  {γ : ProbabilityMeasure (I → Y)} {k : ProbabilityMeasure (I → K)}
  {κ : Kernel (ℕ → Bool) K} [IsMarkovKernel κ]
  {ξ : Kernel (I → ℕ → Bool) (I → K)} [IsMarkovKernel ξ]
  {f : I → K → ℂ}

theorem cells.project {z : K → Z} {L : Kernel Z K} [IsMarkovKernel L]
    (hz : Measurable z) (h : GraphLaw m z L) (hx : MeasurePreserving x η m) :
    ∀ᵐ t ∂m.map z, MeasurePreserving x (cells η (z ∘ x) t) (L t) := by
  haveI := isProbabilityMeasure_map (μ := m) hz.aemeasurable
  have hk : cells m z =ᵐ[m.map z] L := Kernel.ae_eq_of_compProd_eq
    ((show m.map (fun y => (z y,y)) = _ from cells.graph hz).symm.trans h)
  have a := cells.of_link (hz.comp hx.measurable) hx measurable_id hz
    (ae_of_all _ fun _ => rfl) ⟨id,measurable_id,ae_of_all _ fun _ => rfl⟩
  rw [← Measure.map_map hz hx.measurable,hx.map_eq] at a
  filter_upwards [hk,a] with t ht ha
  rwa [← ht]

/-- Disintegration commutes with the lift. Slot regression remains valid for
almost every joint rotation parameter, simultaneously for all events. -/
theorem RotationData.lift (R : RotationData k m d f κ ξ)
    (hx : MeasurePreserving x η m) (hs : Sides η γ)
    (hy : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (ht : SlotEvents γ x) :
    let p := rotationTuple (I := I) (d ∘ x)
    let τ := k.toMeasure.map (rotationTuple d)
    γ.toMeasure.map p = τ ∧ η.map (d ∘ x) = m.map d ∧
    ∀ᵐ q ∂τ,
      MeasurePreserving (fun y i => x (y i)) (cells γ.toMeasure p q) (ξ q) ∧
      SlotEvents ⟨cells γ.toMeasure p q,inferInstance⟩ x ∧
      ∀ i : I, MeasurePreserving (fun y => y i) (cells γ.toMeasure p q)
        (cells η (d ∘ x) (q i)) ∧
        MeasurePreserving x (cells η (d ∘ x) (q i)) (κ (q i)) := by
  intro p τ
  have mp : Measurable p := rotationTuple.meas (R.measurable.comp hx.measurable)
  have mp' := rotationTuple.meas (I := I) R.measurable
  have H : γ.toMeasure.map p = τ :=
    (Measure.map_map mp' hy.measurable).symm.trans (congrArg (Measure.map (rotationTuple d)) hy.map_eq)
  have G : η.map (d ∘ x) = m.map d := by
    rw [← Measure.map_map R.measurable hx.measurable,hx.map_eq]
  refine ⟨H,G,?_⟩
  have joint : ∀ᵐ q ∂τ, MeasurePreserving (fun y i => x (y i))
      (cells γ.toMeasure p q) (ξ q) := cells.project mp' R.fullGraph hy
  have link (i : I) : ∃ a : (ℕ → Bool) → (I → ℕ → Bool), Measurable a ∧
      ∀ᵐ y ∂γ.toMeasure, p y = a ((d ∘ x) (y i)) := by
    obtain ⟨a,ma,ea⟩ := R.links i
    exact ⟨a,ma,hy.quasiMeasurePreserving.ae ea⟩
  have slot (i : I) : ∀ᵐ q ∂τ,
      MeasurePreserving (fun y => y i) (cells γ.toMeasure p q) (cells η (d ∘ x) (q i)) := by
    rw [← H]
    exact cells.of_link mp ⟨measurable_pi_apply i,hs i⟩ (measurable_pi_apply i)
      (R.measurable.comp hx.measurable) (ae_of_all _ fun _ => rfl) (link i)
  have proj (i : I) : ∀ᵐ q ∂τ, MeasurePreserving x (cells η (d ∘ x) (q i)) (κ (q i)) :=
    (R.marginal i).quasiMeasurePreserving.ae (cells.project R.measurable R.localGraph hx)
  have reg : ∀ᵐ q ∂τ, SlotEvents ⟨cells γ.toMeasure p q,inferInstance⟩ x := by
    rw [← H]
    apply ae_all_iff.mpr
    intro i
    obtain ⟨a,ma,ea⟩ := link i
    exact Stable.fibres_of_link (measurable_pi_apply i) hy.measurable hx.measurable mp
      ⟨a ∘ d ∘ x,ma.comp (R.measurable.comp hx.measurable),ea⟩ (ht i)
  filter_upwards [joint,reg,ae_all_iff.mpr slot,ae_all_iff.mpr proj] with q j r s t
  exact ⟨j,r,fun i => ⟨s i,t i⟩⟩

end Dynamics.JointRotation.Join
