import Mixed.Blocks
import Mixed.Core
import Mixed.Entropy
import Mixed.MeanFinish
import Mixed.Norm
import Mixed.Numerical
import Mixed.Rec
import Mixed.Unrounded

/-! # Mixed averages and the deduction of FMK Conjecture 1.7

The general theorem takes a sequence and the block cancellation condition.
The specialization takes the numerical estimate as an explicit argument.
No measure-preserving system is part of that estimate. -/

open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace Mixed

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X} {d : ℕ → ℕ}

/-- The indicator case only needs zero entropy for binary partitions. -/
theorem indicators (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (hz : ZeroEntropy μ T) (hd : ShiftCancellation d) : IndLimit μ T S d := by
  apply indFinal ht hs
  intro A ma h mh bh zero
  exact centered ht hs hz A ma h mh bh (fun b => block hs d hd h mh bh zero b)

/-- Two-map cubic recurrence with existence of the limit. -/
def Cubic (μ : Measure X) (T S : X → X) (d : ℕ → ℕ) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    ∃ L : ℝ, μ.real A ^ 3 ≤ L ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N, μ.real (A ∩ (T^[n+1] ⁻¹' A) ∩
        (S^[d (n+1)] ⁻¹' A))) / (N:ℝ)) atTop (𝓝 L)

/-- Mixed averages and recurrence, Proposition 12.1 of the reviewed manuscript. -/
theorem mixed_averages (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (hz : KSZero μ T) (hd : ShiftCancellation d) :
    (∀ f g : Lp ℂ ∞ μ, L2Limit μ T S d f g) ∧ Cubic μ T S d := by
  have hi := indicators ht hs hz.binary hd
  exact ⟨fun f g => normLimit ht hs f g (extend ht hs hi f g), recurrence ht hs hi⟩

/-- Specialization with two possibly different maps also in the second conclusion. -/
theorem fmk_two_maps (analytic : FMK41) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ) (hz : KSZero μ T) :
    (∀ f g : Lp ℂ ∞ μ, L2Limit μ T S (superTime c) f g) ∧ Cubic μ T S (superTime c) :=
  mixed_averages ht hs hz (analytic.shifts hc hc')

/-- Both bullets as printed in arXiv:2510.11957v1, Conjecture 1.7.
The second bullet uses T in both preimages. The sole external input is
the indicated nonnegative-shift fragment of Proposition 4.1. -/
theorem conjecture_1_7 (analytic : FMK41) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ) (hz : KSZero μ T) :
    (∀ f g : Lp ℂ ∞ μ, L2Limit μ T S (superTime c) f g) ∧ Cubic μ T T (superTime c) :=
  ⟨(fmk_two_maps analytic hc hc' ht hs hz).1, (fmk_two_maps analytic hc hc' ht ht hz).2⟩

/-- Alternative route with cancellation before taking floors, for a single c. -/
theorem of_real_shifts {c : ℝ} (analytic : RealShifts c)
    (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ) (hz : KSZero μ T) :
    (∀ f g : Lp ℂ ∞ μ, L2Limit μ T S (superTime c) f g) ∧ Cubic μ T S (superTime c) :=
  mixed_averages ht hs hz analytic.shifts

end Mixed
