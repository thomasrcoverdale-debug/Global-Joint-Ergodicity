import Dynamics.SevenLiftCountPair

/-! # Disintegration of a counted row at its source label
The sampled state of the base is drawn conditionally on its source
coordinate. Keeping the source index fixed lifts this conditional law
to the sigma-finite counted measure, without any normalization of labels. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.JointRotation.Join
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {U N Ω : Type} [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [Nonempty Ω]
  {ν : Measure U} {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → U}
  {Y : Ω × N → U × N}

def draw (ρ : Measure Ω) [IsProbabilityMeasure ρ] (x : Ω → U) (N : Type) [MeasurableSpace N] :
    Kernel (U × N) (Ω × N) :=
  Kernel.prod (Kernel.prodMkRight N (cells ρ x))
    (Kernel.deterministic Prod.snd measurable_snd)

instance draw.markov : IsMarkovKernel (draw ρ x N) := by unfold draw; infer_instance

theorem draw_apply (z : U × N) :
    draw ρ x N z = (cells ρ x z.1).map (fun w => (w,z.2)) := by
  rw [draw,Kernel.prod_apply,Kernel.prodMkRight_apply,Kernel.deterministic_apply,
    Measure.prod_dirac]

def move (ρ : Measure Ω) [IsProbabilityMeasure ρ] (x : Ω → U) (_mY : Measurable Y) :
    Kernel (U × N) (U × N) :=
  (draw ρ x N).map Y

instance move.markov {mY : Measurable Y} : IsMarkovKernel (move ρ x mY) :=
  Kernel.IsMarkovKernel.map _ mY

theorem move_apply (mY : Measurable Y) (z : U × N) :
    move ρ x mY z = (cells ρ x z.1).map (fun w => Y (w,z.2)) := by
  rw [move,Kernel.map_apply _ mY,draw_apply,Measure.map_map mY measurable_prodMk_right]
  rfl

variable [Countable N] [MeasurableSingletonClass N] {D : N → Set U}
  [StandardBorelSpace U]

theorem counted_integral (md : ∀ n, MeasurableSet (D n)) (hx : MeasurePreserving x ρ ν)
    {f : Ω × N → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z, f z ∂law ρ (pull D x)) =
      ∫⁻ z, ∫⁻ w, f (w,z.2) ∂cells ρ x z.1 ∂law ν D := by
  have msum := measurable_sum (D := pull D x) (fun n => hx.measurable (md n)) mf
  have mix := cells.mixture (η := ρ) hx.measurable
  have read := cells.read (η := ρ) hx.measurable
  rw [hx.map_eq] at mix read
  have mm : Measurable fun z : U × N => ∫⁻ w, f (w,z.2) ∂cells ρ x z.1 := by
    have h : Measurable (fun z => ∫⁻ v, f v ∂draw ρ x N z) := mf.lintegral_kernel
    convert h using 1
    funext z
    rw [draw_apply,lintegral_map mf measurable_prodMk_right]
  rw [lintegral_law _ (D := pull D x) (fun n => hx.measurable (md n)) mf,lintegral_law ν md mm]
  conv_lhs => rw [mix,Measure.lintegral_bind (cells ρ x).aemeasurable msum.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [read] with u hu
  have meas (n : Fibre D u) : Measurable (fun w => f (w,n.val)) := mf.comp measurable_prodMk_right
  rw [← lintegral_tsum (fun n => (meas n).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hu] with w hw
  subst u
  rfl

theorem draw_mixture (md : ∀ n, MeasurableSet (D n)) (hx : MeasurePreserving x ρ ν) :
    draw ρ x N ∘ₘ law ν D = law ρ (pull D x) := by
  apply Measure.ext_of_lintegral
  intro f mf
  rw [Measure.lintegral_bind (draw ρ x N).aemeasurable mf.aemeasurable,counted_integral md hx mf]
  apply lintegral_congr
  intro z
  rw [draw_apply,lintegral_map mf measurable_prodMk_right]

end Dynamics.Joint.Strip.Labels.Counted
