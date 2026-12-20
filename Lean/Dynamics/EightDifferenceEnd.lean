import Dynamics.EightDifferenceStrong
import Dynamics.EightDifferenceTest
import Dynamics.EightDifferenceAC

/-! # Strong convergence of signed differences
Apply the two-slot test to the law of two independent layouts subtracted
coordinatewise. The result is the squared norm of the signed average. -/
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Difference
open Offset Convergence
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X}

theorem signed_differences (hl : ∀ n, Law (ρ n)) (ha : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hc : CancelsOn (eigenProduct μ U) ρ)
    {i j : ι} (hne : i ≠ j) : Strong μ ρ (U i) (U j) i j := by
  have hu (k : ι) := Pres.of_ergodic (he k) (hi k)
  apply lift_strong hl (hu i) (hu j) i j
  intro f mf bf hz
  let F (t : Times ι) := corr2 μ (U i) (U j) f f (t i,t j)
  have hb (t : Times ι) : ‖F t‖ ≤ 1 := by
    have b (x : X) : ‖f ((U i ^ t i) x) * conj (f ((U j ^ t j) x))‖ ≤ 1 := by
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (bf _) (norm_nonneg _) (bf _)
    simpa [F,corr2] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ b)
  have lim : Tendsto (fun n => expect (delta (ρ n)) F) atTop (𝓝 0) :=
    test (fun n => law (hl n)) (ac hl ha) he hi co (cancels hl hc) hne
      (show BM f from ⟨mf,1,zero_le_one,bf⟩) hz
  have l := (Complex.continuous_re.tendsto _).comp lim
  rw [Complex.zero_re] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  refine Eq.trans ?_ (energy (hl n) (hu i) (hu j) (co i j) i j mf bf).symm
  change (expect (delta (ρ n)) F).re = _
  rw [expect_delta (hl n) hb]
  rfl

end Dynamics.JointRotation.Difference
