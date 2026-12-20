import Dynamics.SixthDiagonalCodes
import Dynamics.NextProjectionKernel

/-! # Realising independent draws at different positions in the two tuples -/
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
  {p q : Ω → V} {i j : V → Y} {d : V → ℕ → Bool} {u : Y → ℕ → Bool}

theorem mixed_draws (hp : MeasurePreserving p μ ν) (hq : MeasurePreserving q μ ν)
    (hi : MeasurePreserving i ν ζ) (hj : MeasurePreserving j ν ζ) (hr : D.comap i ≤ H) (same : i ∘ p = j ∘ q)
    (ind : Stable μ (H.comap q) (H.comap p) (D.comap (j ∘ q)))
    (hd : FactorCode ν H d) (hu : FactorCode ζ D u)
    {good : Ω → Prop} (hg : ∀ᵐ x ∂μ, good x) :
    ∀ᵐ t ∂ζ.map u, ∀ᵐ a ∂cells ν (u ∘ i) t, ∀ᵐ b ∂cells ν (u ∘ j) t,
      ∃ x, u (j (q x)) = t ∧ d (p x) = d a ∧ d (q x) = d b ∧ good x := by
  have hp' := hd.pull_code hp
  have hq' := hd.pull_code hq
  have hr' : D.comap (j ∘ q) ≤ H.comap p := by
    rw [← same,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr
  have hu' := hu.pull_code (hj.comp hq)
  have md := hd.measurable.mono hd.le le_rfl
  have mu := hu.measurable.mono hu.le le_rfl
  have mq := hq'.measurable.mono hq'.le le_rfl
  have law := hu'.given_of_stable hp'.le hr' mq
    (fun s hs => ind s (hq'.measurable.comap_le s hs))
  obtain ⟨e,me,read⟩ := hd.read_code (hu.measurable.comp
    (show Measurable[H,D] i from Measurable.of_comap_le hr))
  have ep : ∀ᵐ x ∂μ, (u ∘ j ∘ q) x = e ((d ∘ p) x) := by
    rw [← same]
    exact hp.quasiMeasurePreserving.ae read
  have draw := law.witnesses hp'.le hp'.measurable mq me ep (ep.and hg)
  let b := u ∘ j
  have mb : Measurable b := mu.comp hj.measurable
  have base' : ν.map b = ζ.map u := by unfold b; rw [← Measure.map_map mu hj.measurable,hj.map_eq]
  have joint : μ.map (fun y => ((u ∘ j ∘ q) y,(d ∘ q) y)) = ν.map (fun v => (b v,d v)) :=
    (Measure.map_map (mb.prodMk md) hq.measurable).symm.trans (by rw [hq.map_eq])
  simp only [joint] at draw
  rw [← Measure.map_map md hp.measurable,hp.map_eq] at draw
  let k := (ν.map fun v => (b v,d v)).condKernel
  have link : ∀ᵐ t ∂ζ.map u, MeasurePreserving d (cells ν b t) (k t) := by
    rw [← base']
    apply cells.of_given mb md measurable_id
    exact Stable.given mb.comap_le md (Measurable.of_comap_le le_rfl)
      (fun _ _ => EventuallyEq.rfl)
  have mix := cells.mixture (η := ν) (mu.comp hi.measurable)
  have read' := cells.read (η := ν) (mu.comp hi.measurable)
  rw [← Measure.map_map mu hi.measurable,hi.map_eq] at mix read'
  have both := read.and (ae_of_ae_map md.aemeasurable draw)
  filter_upwards [link,read',fibre_transfer mix both] with t h r ht
  filter_upwards [r,ht] with a ra ha
  have he : e (d a) = t := ha.1.symm.trans ra
  have step := ha.2
  rw [he] at step
  filter_upwards [h.quasiMeasurePreserving.ae step] with v hv
  obtain ⟨x,rx,cx,sx,gx⟩ := hv
  exact ⟨x,sx.trans ((congrArg e rx).trans he),rx,cx,gx⟩
end Dynamics.JointRotation.Join
