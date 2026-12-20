import Dynamics.SevenLiftCountDraw

/-! # Stationarity and reversal for transitions of counted labels
A measure-preserving projection at each end and a bijection of the
active labels on almost every row suffice. The bijections themselves
need no measurability assumption. The target maps on row and index
are required to be measurable. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.JointRotation.Join
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U N Ω : Type} [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace U]
  [Countable N] [MeasurableSingletonClass N] {D : N → Set U}
  {ν : Measure U} {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → U}
  {Y X : Ω × N → U × N}

theorem stationary (md : ∀ n, MeasurableSet (D n))
    (hx : MeasurePreserving x ρ ν) (hy : MeasurePreserving y ρ ν)
    (mY : Measurable Y) (eq : ∀ᵐ w ∂ρ, ∃ e : Fibre D (x w) ≃ Fibre D (y w),
      ∀ i, Y (w,i.val) = lab D (y w) (e i)) :
    move ρ x mY ∘ₘ law ν D = law ν D := by
  unfold move
  rw [← Measure.map_comp _ _ mY, draw_mixture md hx]
  exact (target_pres md hx.measurable hy mY eq).map_eq

omit [Countable N] in
theorem draw_source (D : N → Set U) (hx : MeasurePreserving x ρ ν) :
    ∀ᵐ z ∂law ν D, ∀ᵐ w ∂draw ρ x N z, source x w = z := by
  have read := cells.read (η := ρ) hx.measurable
  rw [hx.map_eq] at read
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae read] with z hz
  rw [draw_apply]
  have ms : MeasurableSet {w : Ω × N | source x w = z} :=
    source_meas hx.measurable (measurableSet_singleton z)
  exact (ae_map_iff measurable_prodMk_right.aemeasurable ms).mpr
    (hz.mono fun w hw => Prod.ext hw rfl)

theorem move_pair (md : ∀ n, MeasurableSet (D n))
    (hx : MeasurePreserving x ρ ν) (mY : Measurable Y) :
    (law ν D ⊗ₘ move ρ x mY) = (law ρ (pull D x)).map (fun w => (source x w,Y w)) := by
  haveI : IsProbabilityMeasure ν := by
    rw [← hx.map_eq]
    exact isProbabilityMeasure_map hx.measurable.aemeasurable
  apply Measure.ext_of_lintegral
  intro f mf
  have mp := (source_meas hx.measurable).prodMk mY
  rw [Measure.lintegral_compProd mf,lintegral_map mf mp,← draw_mixture md hx,
    Measure.lintegral_bind (f := fun a => f (source x a,Y a)) (draw ρ x N).aemeasurable (mf.comp mp).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [draw_source D hx] with z hz
  rw [move, Kernel.lintegral_map (g' := fun b => f (z,b)) _ mY z (mf.comp measurable_prodMk_left)]
  apply lintegral_congr_ae
  filter_upwards [hz] with w hw
  simp only [Function.comp_apply,hw]

theorem reverse (md : ∀ n, MeasurableSet (D n))
    (hx : MeasurePreserving x ρ ν) (hy : MeasurePreserving y ρ ν)
    (mY : Measurable Y) (mX : Measurable X)
    (eq : ∀ᵐ w ∂ρ, ∃ e : Fibre D (x w) ≃ Fibre D (y w),
      ∀ i, Y (w,i.val) = lab D (y w) (e i) ∧ X (w,(e i).val) = lab D (x w) i) :
    (law ν D ⊗ₘ move ρ x mY).map Prod.swap = law ν D ⊗ₘ move ρ y mX := by
  have mp := (source_meas hx.measurable).prodMk mY
  rw [move_pair md hx mY, move_pair md hy mX, Measure.map_map measurable_swap mp]
  apply reindex md hx.measurable hy.measurable (measurable_swap.comp mp)
    ((source_meas hy.measurable).prodMk mX)
  filter_upwards [eq] with w hw
  obtain ⟨e,he⟩ := hw
  exact ⟨e,fun i => Prod.ext (he i).1 (he i).2.symm⟩

end Dynamics.Joint.Strip.Labels.Counted
