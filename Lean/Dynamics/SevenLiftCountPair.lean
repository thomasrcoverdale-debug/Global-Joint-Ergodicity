import Dynamics.SevenLiftCountBound
import Dynamics.FourthCondition

/-! # Reindexing counted rows along a measured source and target -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted

variable {U N Ω V : Type} [MeasurableSpace U] [MeasurableSpace N]
  [Countable N] [MeasurableSingletonClass N] [MeasurableSpace Ω] [MeasurableSpace V]
  {D : N → Set U} {ν : Measure U} {ρ : Measure Ω} {x y : Ω → U}
  {Y : Ω × N → U × N}

theorem lintegral_law (ν : Measure U) (md : ∀ n, MeasurableSet (D n))
    {f : U × N → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z, f z ∂law ν D) = ∫⁻ u, ∑' i, f (lab D u i) ∂ν := by
  rw [← mixture ν md,Measure.lintegral_bind (kernel md).aemeasurable mf.aemeasurable]
  apply lintegral_congr
  intro u
  rw [row,lintegral_sum_measure]
  exact tsum_congr fun _ => lintegral_dirac' _ mf

theorem measurable_sum (md : ∀ n, MeasurableSet (D n))
    {f : U × N → ℝ≥0∞} (mf : Measurable f) :
    Measurable fun u => ∑' i, f (lab D u i) := by
  have h : Measurable (fun u => ∫⁻ z, f z ∂kernel md u) := mf.lintegral_kernel
  convert h using 1
  ext u : 1
  rw [row,lintegral_sum_measure]
  exact tsum_congr fun _ => (lintegral_dirac' _ mf).symm

def pull (D : N → Set U) (x : Ω → U) (n : N) := x ⁻¹' D n
def source (x : Ω → U) (z : Ω × N) := (x z.1,z.2)

omit [Countable N] [MeasurableSingletonClass N] in
theorem source_meas (mx : Measurable x) : Measurable (source (N := N) x) :=
  (mx.comp measurable_fst).prodMk measurable_snd

theorem source_pres (md : ∀ n, MeasurableSet (D n))
    (hx : MeasurePreserving x ρ ν) :
    MeasurePreserving (source x) (law ρ (pull D x)) (law ν D) := by
  refine ⟨source_meas hx.measurable,Measure.ext_of_lintegral _ ?_⟩
  intro f mf
  rw [lintegral_map mf (source_meas hx.measurable),
    lintegral_law ρ (f := fun z => f (source x z)) (D := pull D x) (fun n => hx.measurable (md n)) (mf.comp (source_meas hx.measurable)),
    lintegral_law ν md mf]
  rw [← hx.map_eq,lintegral_map (measurable_sum md mf) hx.measurable]
  rfl

theorem reindex (md : ∀ n, MeasurableSet (D n)) (mx : Measurable x) (my : Measurable y)
    {f g : Ω × N → V} (mf : Measurable f) (mg : Measurable g)
    (eq : ∀ᵐ w ∂ρ, ∃ e : Fibre D (x w) ≃ Fibre D (y w),
      ∀ i, f (w,i.val) = g (w,(e i).val)) :
    (law ρ (pull D x)).map f = (law ρ (pull D y)).map g := by
  apply Measure.ext_of_lintegral
  intro h mh
  rw [lintegral_map mh mf,lintegral_map mh mg,
    lintegral_law ρ (f := fun z => h (f z)) (D := pull D x) (fun n => mx (md n)) (mh.comp mf),
    lintegral_law ρ (f := fun z => h (g z)) (D := pull D y) (fun n => my (md n)) (mh.comp mg)]
  apply lintegral_congr_ae
  filter_upwards [eq] with w hw
  obtain ⟨e,he⟩ := hw
  exact (tsum_congr fun i => congrArg h (he i)).trans
    (e.tsum_eq (fun i => h (g (w,i.val))))

theorem target_pres (md : ∀ n, MeasurableSet (D n)) (mx : Measurable x)
    (hy : MeasurePreserving y ρ ν) (mY : Measurable Y)
    (eq : ∀ᵐ w ∂ρ, ∃ e : Fibre D (x w) ≃ Fibre D (y w),
      ∀ i, Y (w,i.val) = lab D (y w) (e i)) :
    MeasurePreserving Y (law ρ (pull D x)) (law ν D) :=
  ⟨mY,(reindex md mx hy.measurable mY (source_meas hy.measurable) eq).trans (source_pres md hy).map_eq⟩

end Dynamics.Joint.Strip.Labels.Counted
