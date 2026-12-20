import Dynamics.NextMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded convergence in L² for representatives -/
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Convergence
set_option maxHeartbeats 800000

theorem bounded_L2 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : ℕ → X → ℂ} {p : X → ℂ}
    (mg : ∀ n, AEMeasurable (g n) μ) (mp : AEMeasurable p μ)
    (bg : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ 1)
    (hp : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (p x))) :
    Tendsto (fun n => element μ (g n)) atTop (𝓝 (element μ p)) := by
  have bp : ∀ᵐ x ∂μ, ‖p x‖ ≤ 1 := by
    filter_upwards [ae_all_iff.mpr bg,hp] with x hx h
    exact le_of_tendsto h.norm (Eventually.of_forall hx)
  let F (n : ℕ) (x : X) := ‖g n x - p x‖ ^ 2
  have fm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((mg n).sub mp).norm.pow_const 2).aestronglyMeasurable
  have fb (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2:ℝ)^2 := by
    filter_upwards [bg n,bp] with x hx hy
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by simpa [one_add_one_eq_two] using add_le_add hx hy)) 2
  have fl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hp] with x hx
    simpa [F] using ((hx.sub_const (p x)).norm.pow 2)
  have lim := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun _ => (2:ℝ)^2) fm (integrable_const _) fb fl
  have mg' (n : ℕ) : MemLp (g n) 2 μ :=
    MemLp.of_bound (mg n).aestronglyMeasurable 1 (bg n)
  have mp' : MemLp p 2 μ := MemLp.of_bound mp.aestronglyMeasurable 1 bp
  have d (n : ℕ) : dist (element μ (g n)) (element μ p) =
      Real.sqrt (∫ x, F n x ∂μ) := by
    rw [element,element,dif_pos (mg' n),dif_pos mp']
    exact dist_integral (mg' n).coeFn_toLp mp'.coeFn_toLp
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [d]
  simpa using lim.sqrt

end Dynamics.JointRotation.Sequences
