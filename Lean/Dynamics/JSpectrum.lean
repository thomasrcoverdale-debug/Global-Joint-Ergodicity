import Dynamics.JDouble
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

local instance measCirc : MeasurableSpace Circle := borel Circle
local instance borelCirc : BorelSpace Circle := ⟨rfl⟩

abbrev Spectrum (ι : Type) := (ι → Circle) × (ι → Circle)

theorem paired_bound (θ : Spectrum ι) (p : PairTimes ι) : ‖paired θ p‖ = 1 := by
  simp only [paired,norm_mul,phase_norm,one_mul]

theorem paired_cont (m : PairTimes ι) : Continuous (fun θ : Spectrum ι => paired θ m) := by
  have H (n : Times ι) : Continuous (fun z : ι → Circle => phase z n) := by
    apply continuous_finset_prod
    intro i _
    have hh : Continuous (fun z : ι → Circle => ((z i ^ n i : Circle) : ℂ)) :=
      continuous_subtype_val.comp ((continuous_apply i).zpow _)
    simp_rw [coe_pow] at hh
    exact hh
  exact ((H m.1).comp continuous_fst).mul ((H m.2).comp continuous_snd)

def transform (μ : Measure (Spectrum ι)) (m : PairTimes ι) :=
  ∫ θ, paired θ m ∂μ

/-- This spectral hypothesis only involves the correlation kernel. It makes
no reference to the sequence of sampling laws. Signed and complex measures
are accommodated by taking linear combinations of positive measures. -/
inductive Spectral : (PairTimes ι → ℂ) → Prop
  | basic (μ : Measure (Spectrum ι)) [IsFiniteMeasure μ] (h : μ {1} = 0) :
      Spectral (transform μ)
  | add {f g} : Spectral f → Spectral g → Spectral (fun p => f p + g p)
  | scale (c : ℂ) {f} : Spectral f → Spectral (fun p => c * f p)

variable {ρ : ℕ → Times ι → ℝ}
theorem transform_limit (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (μ : Measure (Spectrum ι)) [IsFiniteMeasure μ] (hz : μ {1} = 0) :
    Tendsto (fun n => expect (twice (ρ n)) (transform μ)) atTop (𝓝 0) := by
  classical
  let F := fun n (θ : Spectrum ι) => expect (twice (ρ n)) (paired θ)
  have m (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have ht := (double_prob (q := ρ n) (h n)).2.summable
    have cb := continuous_tsum (f := fun m (θ : Spectrum ι) =>
        (twice (ρ n) m : ℂ) * paired θ m)
      (fun m => continuous_const.mul (paired_cont m)) ht
      (fun m θ => by
        rw [norm_mul,paired_bound,mul_one,Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ((double_prob (q := ρ n) (h n)).1 m)])
    exact cb.aestronglyMeasurable
  have ub n : ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ 1 :=
    ae_of_all _ fun θ => (bounded_sum (double_prob (q := ρ n) (h n))
      (f := paired θ) (fun _ => (paired_bound _ _).le)).2
  have ht : ∀ᵐ θ ∂μ, Tendsto (fun n => F n θ) atTop (𝓝 0) := by
    have hne : ∀ᵐ θ ∂μ, θ ≠ (1 : Spectrum ι) := by simpa [ae_iff] using hz
    exact hne.mono (fun θ hθ => double_cancellation h hc θ hθ)
  have hc' := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => 0)
    (fun _ => 1) m (integrable_const _) ub ht
  rw [integral_zero] at hc'
  refine hc'.congr fun n => ?_
  exact (exchange (μ := μ) (double_prob (q := ρ n) (h n)) (fun m θ => paired θ m)
    (fun m => (paired_cont m).measurable) (fun m θ => (paired_bound θ m).le)).symm

theorem Spectral.limit {f : PairTimes ι → ℂ} (hf : Spectral f)
    (h : ∀ n, Law (ρ n)) (hc : Cancels ρ) :
    (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) ∧ Tendsto (fun n => expect (twice (ρ n)) f) atTop (𝓝 0) := by
  induction hf with
  | basic μ hμ =>
    refine ⟨⟨1 * μ.real Set.univ,fun p => norm_integral_le_of_norm_le_const ?_⟩,
      transform_limit h hc μ hμ⟩
    exact ae_of_all _ fun θ => (paired_bound θ p).le
  | @add f g _ _ ih ik =>
    obtain ⟨⟨C,hf⟩,ht⟩ := ih
    obtain ⟨⟨D,hg⟩,hu⟩ := ik
    refine ⟨⟨C+D,fun p => (norm_add_le _ _).trans (add_le_add (hf p) (hg p))⟩,?_⟩
    have hh := ht.add hu
    rw [zero_add] at hh
    refine hh.congr fun n => ?_
    have q := double_prob (q := ρ n) (h n)
    simp only [expect,mul_add,(bounded_sum q hf).1.of_norm.tsum_add (bounded_sum q hg).1.of_norm]
  | @scale c f _ ih =>
    obtain ⟨⟨C,hf⟩,ht⟩ := ih
    refine ⟨⟨‖c‖ * C, fun p => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hf p) (norm_nonneg _))⟩,?_⟩
    have hh := ht.const_mul c
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    change c * expect _ _ = _
    rw [expect,←tsum_mul_left]
    apply tsum_congr
    intro m
    ring
end Dynamics.JointRotation


