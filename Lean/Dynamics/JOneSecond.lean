import Dynamics.JOneBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {V : Equiv.Perm X}

theorem tilted_second (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (hv : Pres μ V) (i : ι) (θ : ι → Circle) {f : X → ℂ}
    (hf : BM f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (h : Spectral (fun p : PairTimes ι => (phase θ p.1 * conj (phase θ p.2)) *
      corr2 μ V V f f (p.1 i, p.2 i))) :
    Tendsto (fun n => ∫ x, ‖tilted (ρ n) i θ V f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let F := fun (m : Times ι) (x : X) => phase θ m * f ((V ^ m i) x)
  have fm (m) : Measurable (F m) :=
    measurable_const.mul (hf.1.comp (hv (m i)).measurable)
  have fb (m x) : ‖F m x‖ ≤ 1 := by
    unfold F
    rw [norm_mul,phase_norm,one_mul]
    exact hb _
  have eq : (fun p : PairTimes ι => (phase θ p.1 * conj (phase θ p.2)) *
        corr2 μ V V f f (p.1 i, p.2 i)) = covariance μ F 0 := by
    funext p
    simp only [covariance,F,corr2,sub_zero,map_mul,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by ring
  rw [eq] at h
  have hr := (h.limit hl hc).2
  have eq' (n) : expect (twice (ρ n)) (covariance μ F 0) =
      ((∫ x, ‖tilted (ρ n) i θ V f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simpa only [sub_zero] using square_identity (μ := μ) (q := ρ n) (hl n) fm fb 0
  simpa only [Function.comp_def,eq', Complex.ofReal_re,Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp hr
end Dynamics.JointRotation

