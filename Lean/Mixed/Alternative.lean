import Mixed.Conjecture
import Mixed.Raw

/-! # Conjecture 1.7 from the real-valued exponential estimate -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Mixed

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X}

/-- The two printed conclusions of FMK Conjecture 1.7, using only the
nonnegative-shifts fragment of Theorem 1.4 as external input. -/
theorem conjecture_1_7_of_real (analytic : FMK14) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ) (hz : KSZero μ T) :
    (∀ f g : Lp ℂ ∞ μ, L2Limit μ T S (superTime c) f g) ∧ Cubic μ T T (superTime c) :=
  ⟨(of_real_shifts (analytic.realShifts hc hc') ht hs hz).1,
    (of_real_shifts (analytic.realShifts hc hc') ht ht hz).2⟩

end Mixed
