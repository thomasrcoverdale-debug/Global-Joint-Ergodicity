import Dynamics.JSpecPos
import Dynamics.JDouble

/-! # The squared norm of a difference average

Translation reduces the Gram matrix to the two-time correlation. Independent
sampling then gives the squared norm as a single double expectation. -/
open Filter MeasureTheory Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Difference
set_option maxHeartbeats 650000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {U V : Equiv.Perm X} {q : Times ι → ℝ} {f : X → ℂ}

theorem cov (hu : Pres μ U) (hv : Pres μ V) (co : Commute U V)
    (f : X → ℂ) (m n m' n' : ℤ) :
    (∫ x, f ((U ^ m * V ^ (-n)) x) * conj (f ((U ^ m' * V ^ (-n')) x)) ∂μ) =
      corr2 μ U V f f (m-m',n-n') :=
  (corr_gram μ hu hv co f f (m,n) (m',n')).symm

theorem pres (hu : Pres μ U) (hv : Pres μ V) (m n : ℤ) :
    MeasurePreserving ⇑(U ^ m * V ^ (-n)) μ μ :=
  (hu m).comp (hv (-n))

variable [IsProbabilityMeasure μ]

theorem energy (hq : Law q) (hu : Pres μ U) (hv : Pres μ V) (co : Commute U V)
    (i j : ι) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, ‖expect q (fun t => f ((U ^ t i * V ^ (-(t j))) x))‖ ^ 2 ∂μ) =
      (expect (twice q) (fun p => corr2 μ U V f f (p.1 i - p.2 i,p.1 j - p.2 j))).re := by
  let F (t : Times ι) (x : X) := f ((U ^ t i * V ^ (-(t j))) x)
  have h (t) : Measurable (F t) := mf.comp (pres hu hv (t i) (t j)).measurable
  have e : covariance μ F 0 =
      (fun p : PairTimes ι => corr2 μ U V f f (p.1 i - p.2 i,p.1 j - p.2 j)) := by
    funext p
    simp only [covariance,sub_zero]
    exact cov hu hv co f _ _ _ _
  rw [← e,square_identity hq h (fun _ _ => bf _) 0,Complex.ofReal_re]
  simp only [sub_zero,F]

end Dynamics.JointRotation.Difference
