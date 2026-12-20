import Dynamics.SixthDiagonalCodes

/-! # Returning from paired parameter codes to the original sample laws -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1536

variable {Ω V Y : Type} {H : MeasurableSpace V} {D : MeasurableSpace Y}
  [m : MeasurableSpace Ω] [StandardBorelSpace Ω] [r : MeasurableSpace V]
  [StandardBorelSpace V] [Nonempty V]
  [l : MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure V} [IsProbabilityMeasure ν] {ζ : Measure Y}
  {p q : Ω → V} {i : V → Y} {d : V → ℕ → Bool} {u : Y → ℕ → Bool}

theorem realised_draws (hp : MeasurePreserving p μ ν) (hq : MeasurePreserving q μ ν)
    (hi : MeasurePreserving i ν ζ) (hr : D.comap i ≤ H) (same : i ∘ p = i ∘ q)
    (ind : Stable μ (H.comap q) (H.comap p) (D.comap (i ∘ q)))
    (hd : FactorCode ν H d) (hu : FactorCode ζ D u)
    {good : Ω → Prop} (hg : ∀ᵐ x ∂μ, good x) :
    ∀ᵐ t ∂ζ.map u, ∀ᵐ a ∂cells ν (u ∘ i) t, ∀ᵐ b ∂cells ν (u ∘ i) t,
      ∃ x, u (i (q x)) = t ∧ d (p x) = d a ∧ d (q x) = d b ∧ good x := by
  have hp' := hd.pull_code hp
  have hq' := hd.pull_code hq
  have hr' : D.comap (i ∘ q) ≤ H.comap p := by
    rw [← same,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr
  have hu' := hu.pull_code (hi.comp hq)
  have md := hd.measurable.mono hd.le le_rfl
  have mu := hu.measurable.mono hu.le le_rfl
  have mq := hq'.measurable.mono hq'.le le_rfl
  have law := hu'.given_of_stable hp'.le hr' mq
    (fun s hs => ind s (hq'.measurable.comap_le s hs))
  have pair : μ.map (d ∘ p) = μ.map (d ∘ q) := by
    rw [← Measure.map_map md hp.measurable,← Measure.map_map md hq.measurable,hp.map_eq,hq.map_eq]
  have base : μ.map (u ∘ i ∘ q) = ζ.map u := by
    rw [← Measure.map_map mu (hi.comp hq).measurable,(hi.comp hq).map_eq]
  obtain ⟨e,me,read⟩ := hd.read_code (hu.measurable.comp
    (show Measurable[H,D] i from Measurable.of_comap_le hr))
  have ep : ∀ᵐ x ∂μ, (u ∘ i ∘ q) x = e ((d ∘ p) x) := by
    rw [← same]
    exact hp.quasiMeasurePreserving.ae read
  have eq : ∀ᵐ x ∂μ, (u ∘ i ∘ q) x = e ((d ∘ q) x) :=
    hq.quasiMeasurePreserving.ae read
  have draw := law.diagonal hp'.le hp'.measurable mq me ep eq pair hg
  let b := u ∘ i
  have mb : Measurable b := mu.comp hi.measurable
  have base' : ν.map b = ζ.map u := by unfold b; rw [← Measure.map_map mu hi.measurable,hi.map_eq]
  have joint : μ.map (fun y => ((u ∘ i ∘ q) y,(d ∘ q) y)) = ν.map (fun v => (b v,d v)) :=
    (Measure.map_map (mb.prodMk md) hq.measurable).symm.trans (by rw [hq.map_eq])
  simp only [joint,base] at draw
  let k := (ν.map fun v => (b v,d v)).condKernel
  have link : ∀ᵐ t ∂ζ.map u, MeasurePreserving d (cells ν b t) (k t) := by
    rw [← base']
    apply cells.of_given mb md measurable_id
    exact Stable.given mb.comap_le md (Measurable.of_comap_le le_rfl)
      (fun _ _ => EventuallyEq.rfl)
  filter_upwards [link,draw] with t h ht
  filter_upwards [h.quasiMeasurePreserving.ae ht] with a ha
  exact h.quasiMeasurePreserving.ae ha

end Dynamics.JointRotation.Join
