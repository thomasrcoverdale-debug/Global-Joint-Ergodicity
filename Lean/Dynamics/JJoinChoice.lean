import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # A single component, a finite choice of shifts, and a single fibre
The order of the quantifiers forces fixed data along an infinite subsequence.
Here positive upper mass is expressed directly by the tail filter. -/
noncomputable section
namespace Dynamics.Joint.Strip
open MeasureTheory Filter Topology
open scoped Classical

def Positive (u : ℕ → ℝ) : Prop := ∃ δ > 0, ∃ᶠ N in atTop, δ ≤ u N

theorem Positive.mono {x y : ℕ → ℝ} (h : Positive x) (le : ∀ n, x n ≤ y n) :
    Positive y := by
  obtain ⟨δ,hδ,hf⟩ := h
  exact ⟨δ,hδ,hf.mono (fun n hn => hn.trans (le n))⟩

theorem Positive.not_zero {u : ℕ → ℝ} (h : Positive u) :
    ¬ Tendsto u atTop (𝓝 0) := by
  rintro lim
  obtain ⟨δ,hδ,hf⟩ := h
  exact hf (lim.eventually (gt_mem_nhds hδ) |>.mono (fun _ h => not_le.mpr h))

theorem not_positive {u : ℕ → ℝ} (h : ¬ Positive u) (hu : ∀ n, 0 ≤ u n) :
    Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have a : ¬ ∃ᶠ n in atTop, ε ≤ u n := fun hy => h ⟨ε,hε,hy⟩
  filter_upwards [not_frequently.mp a] with n hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (hu n)]
  exact lt_of_not_ge hn

variable {Z X D : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]

/-- Choosing a single component or a single rotation coordinate. -/
theorem fixed_fiber (p : ℕ → Z → ℝ) (hm : ∀ N, AEStronglyMeasurable (p N) μ)
    (b : ∀ N z, p N z ∈ Set.Icc (0:ℝ) 1)
    (good : Z → Prop) (hg : ∀ᵐ z ∂μ, good z)
    (h : Positive (fun N => ∫ z, p N z ∂μ)) :
    ∃ z, good z ∧ Positive (fun N => p N z) := by
  by_contra! hn
  have lim : ∀ᵐ z ∂μ, Tendsto (fun N => p N z) atTop (𝓝 ((fun _ => (0:ℝ)) z)) := by
    filter_upwards [hg] with z hz
    exact not_positive (hn z hz) (fun n => (b n z).1)
  have bound (N : ℕ) : ∀ᵐ z ∂μ, ‖p N z‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (b N z).1]
    exact (b N z).2
  apply h.not_zero
  simpa using tendsto_integral_of_dominated_convergence (F := p)
    (f := fun _ => (0:ℝ)) (fun _ => 1) hm (integrable_const 1) bound lim

/-- A single tuple of pieces and shifts suffices. No pointwise choice
depending on the sample size is permitted. -/
theorem fixed_choice [Fintype D] (p : D → ℕ → ℝ)
    (hp : ∀ d N, 0 ≤ p d N) (h : Positive (fun N => ∑ d, p d N)) :
    ∃ d, Positive (p d) := by
  by_contra! hn
  apply h.not_zero
  simpa using tendsto_finset_sum Finset.univ (fun d _ => not_positive (hn d) (hp d))

def mean (ρ : X → ℝ) (u : X → ℝ) : ℝ := ∑' x, ρ x * u x
def mass (ρ : X → ℝ) (s : Set X) : ℝ := mean ρ (s.indicator fun _ => 1)

variable {ρ : ℕ → X → ℝ}

theorem weighted {q u : X → ℝ} (law : (∀ x, 0 ≤ q x) ∧ HasSum q 1)
    (b : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun x => q x * u x) ∧ mean q u ∈ Set.Icc (0:ℝ) 1 := by
  have lo x := mul_nonneg (law.1 x) (b x).1
  have hi x : q x * u x ≤ q x := mul_le_of_le_one_right (law.1 x) (b x).2
  have ss := Summable.of_nonneg_of_le lo hi law.2.summable
  exact ⟨ss, tsum_nonneg lo, (ss.tsum_le_tsum hi law.2.summable).trans_eq law.2.tsum_eq⟩

theorem mass_mono {q u : X → ℝ} {s : Set X}
    (law : (∀ x, 0 ≤ q x) ∧ HasSum q 1) (b : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x, 0 < u x → x ∈ s) : mean q u ≤ mass q s := by
  have b' : ∀ x, (s.indicator fun _ => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := by
    intro x; by_cases hx : x ∈ s <;> simp [hx]
  refine (weighted law b).1.tsum_le_tsum ?_ (weighted law b').1
  intro x
  apply mul_le_mul_of_nonneg_left _ (law.1 x)
  by_cases hx : x ∈ s
  · simpa [hx] using (b x).2
  · simpa [hx] using le_of_not_gt (fun hp => hx (h x hp))

end Dynamics.Joint.Strip
