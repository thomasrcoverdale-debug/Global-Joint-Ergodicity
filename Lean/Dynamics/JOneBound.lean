import Dynamics.JOneBase
import Dynamics.JALimit

open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}

theorem tilted_bm {r : Times ι → ℝ} (hl : Law r) {V : Equiv.Perm X}
    (hv : Pres μ V) (i : ι) (θ : ι → Circle) {g : X → ℂ} (hg : BM g) :
    BM (tilted r i θ V g) := by
  obtain ⟨hm,B,hB,hb⟩ := hg
  have hs (x : X) := bounded_sum (q := r) hl
    (f := fun m => phase θ m * g ((V ^ m i) x)) (C := B)
    (fun m => by rw [norm_mul,phase_norm,one_mul]; exact hb _)
  refine ⟨?_,B,hB,fun x => (hs x).2⟩
  have ha (m : Times ι) : Measurable (fun x =>
      (r m : ℂ) * (phase θ m * g ((V ^ m i) x))) :=
    measurable_const.mul (measurable_const.mul (hm.comp (hv (m i)).measurable))
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Times ι)))
    (fun s => s.measurable_sum (fun m _ => ha m)) (tendsto_pi_nhds.mpr
      (fun x => (hs x).1.of_norm.hasSum))

/-- Transfer the unit-ball second-moment estimate to arbitrary bounded
measurable centred observables and to the first absolute moment. -/
theorem tilted_limit [IsProbabilityMeasure μ] {ρ : ℕ → Times ι → ℝ}
    (hl : ∀ n, Law (ρ n)) {V : Equiv.Perm X} (hv : Pres μ V) (i : ι) (θ : ι → Circle)
    {g : X → ℂ} (hg : BM g)
    (sq : ∀ f : X → ℂ, BM f → (∀ x, ‖f x‖ ≤ 1) → (∫ x, f x ∂μ) = 0 →
      Tendsto (fun n => ∫ x, ‖tilted (ρ n) i θ V f x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (zero : (∫ x, g x ∂μ) = 0) :
    Tendsto (fun n => ∫ x, ‖tilted (ρ n) i θ V g x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨hm,B,hB,hb⟩ := hg
  let C := B + 1
  have hc : 0 < C := by unfold C; positivity
  have hn : (C:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let f : X → ℂ := fun x => (C:ℂ)⁻¹ * g x
  have b (x : X) : ‖f x‖ ≤ 1 := by
    unfold f
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,inv_mul_le_one₀ hc]
    exact (hb x).trans (le_add_of_nonneg_right zero_le_one)
  have hf : BM f := ⟨measurable_const.mul hm,1,zero_le_one,b⟩
  have hf0 : (∫ x, f x ∂μ) = 0 := by
    unfold f
    rw [integral_const_mul,zero,mul_zero]
  have ht : Tendsto (fun n => ∫ x, ‖tilted (ρ n) i θ V f x‖ ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(sq f hf b hf0).eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h2 := (first_second (μ := μ) _ (tilted_bm (hl n) hv i θ hf)).trans_lt h
    nlinarith
  have eq (n) (x) : tilted (ρ n) i θ V g x = (C:ℂ) * tilted (ρ n) i θ V f x := by
    unfold tilted f
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [mul_left_comm (C:ℂ),mul_left_comm (C:ℂ),mul_inv_cancel_left₀ hn]
  simp only [eq,norm_mul,integral_const_mul]
  simpa using ht.const_mul ‖(C:ℂ)‖

end Dynamics.JointRotation
