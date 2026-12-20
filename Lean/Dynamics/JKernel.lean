import Dynamics.JRotation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X : Type} [Fintype ι]

open scoped Classical
abbrev Times (ι : Type) := ι → ℤ
abbrev PairTimes (ι : Type) := Times ι × Times ι
def Cancels (ρ : ℕ → Times ι → ℝ) := ∀ θ : ι → Circle, θ ≠ 1 →
  Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0)

variable {A B : Type}
def expect (q : A → ℝ) (f : A → ℂ) : ℂ := ∑' a, (q a : ℂ) * f a
def prob (q : A → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ HasSum q 1
def twice (q : A → ℝ) (p : A × A) : ℝ := q p.1 * q p.2

theorem double_prob {q : A → ℝ} (hq : prob q) : prob (twice q) := by
  refine ⟨fun p => mul_nonneg (hq.1 p.1) (hq.1 p.2), ?_⟩
  have h := hq.2.summable.mul_of_nonneg hq.2.summable hq.1 hq.1
  have hx : ∑' p, twice q p = 1 := by
    unfold twice
    rw [h.tsum_prod]
    simp only [tsum_mul_left, hq.2.tsum_eq, mul_one]
  exact (show Summable (twice q) from h).hasSum_iff.mpr hx

theorem bounded_sum {q : A → ℝ} (hq : prob q) {f : A → ℂ} {C : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ C) :
    Summable (fun a => ‖(q a : ℂ) * f a‖) ∧ ‖expect q f‖ ≤ C := by
  have h := hq.2.mul_right C
  have le (a : A) : ‖(q a : ℂ) * f a‖ ≤ q a * C := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq.1 a)]
    exact mul_le_mul_of_nonneg_left (hf a) (hq.1 a)
  have hs := Summable.of_norm_bounded _ h.summable le
  refine ⟨hs.norm, (norm_tsum_le_tsum_norm hs.norm).trans ?_⟩
  exact (hs.norm.tsum_le_tsum le h.summable).trans (by rw [h.tsum_eq,one_mul])

theorem product_expect {q : A → ℝ} (hq : prob q) {f g : A → ℂ}
    {C D : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) (hg : ∀ a, ‖g a‖ ≤ D) :
    expect (twice q) (fun p => f p.1 * g p.2) = expect q f * expect q g := by
  unfold expect
  rw [tsum_mul_tsum_of_summable_norm (bounded_sum hq hf).1 (bounded_sum hq hg).1]
  apply tsum_congr
  intro p
  simp only [twice,Complex.ofReal_mul]
  ring

def phase (θ : ι → Circle) (m : Times ι) : ℂ := ∏ i, (θ i : ℂ) ^ m i
def paired (θ : (ι → Circle) × (ι → Circle)) (m : PairTimes ι) :=
  phase θ.1 m.1 * phase θ.2 m.2

theorem phase_norm (θ : ι → Circle) (m : Times ι) : ‖phase θ m‖ = 1 := by
  simp [phase,norm_prod,norm_zpow]

theorem phase_one (m : Times ι) : phase 1 m = 1 := by simp [phase]
theorem fourier_one {q : Times ι → ℝ} (hq : Law q) : fourier q 1 = 1 := by
  change (∑' m, (q m : ℂ) * phase 1 m) = _
  simp only [phase_one, mul_one, ← Complex.ofReal_tsum, hq.2.tsum_eq, Complex.ofReal_one]

variable {ρ : ℕ → Times ι → ℝ}
theorem double_cancellation (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (θ : (ι → Circle) × (ι → Circle)) (hne : θ ≠ 1) :
    Tendsto (fun n => expect (twice (ρ n)) (paired θ)) atTop (𝓝 0) := by
  have hp (n : ℕ) : expect (twice (ρ n)) (paired θ) =
      fourier (ρ n) θ.1 * fourier (ρ n) θ.2 :=
    product_expect (q := ρ n) (h n) (f := phase θ.1) (g := phase θ.2)
      (fun a => (phase_norm _ a).le) (fun a => (phase_norm _ a).le)
  simp_rw [hp]
  by_cases h1 : θ.1 = 1
  · have h2 : θ.2 ≠ 1 := fun he => hne (Prod.ext h1 he)
    simpa only [h1, fun n => fourier_one (h n), one_mul] using
      (show Tendsto (fun n => fourier (ρ n) θ.2) atTop (𝓝 0) from hc _ h2)
  by_cases h2 : θ.2 = 1
  · simpa only [h2, fun n => fourier_one (h n), mul_one] using hc _ h1
  simpa using (hc _ h1).mul (hc _ h2)

end Dynamics.JointRotation


