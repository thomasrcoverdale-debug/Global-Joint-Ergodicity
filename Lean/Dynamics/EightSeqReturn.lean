import Dynamics.EightSeqCorrelation
import Dynamics.EightSeqBohr

/-! # Continuity of projected correlations at Bohr zero
The approximate eigenfunction expansion may depend on the slot. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Recurrence
set_option maxHeartbeats 1200000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {f₀ : X → ℂ}

omit [Fintype ι] in
theorem prod_diff (a b : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (s : Finset ι) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have eq : a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
        (a i - b i) * (∏ j ∈ s, a j) + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) := by ring
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_prod]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => ha j))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih

omit [MeasurableSpace X] in
theorem tensor_bound (U : ι → Equiv.Perm X) (h : ∀ i x, ‖f i x‖ ≤ 1)
    (m : Times ι) (x : X) : ‖tensor U f m x‖ ≤ 1 := by
  rw [tensor,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => h i _

theorem corr_bound (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (b₀ : ∀ x, ‖f₀ x‖ ≤ 1) (b : ∀ i x, ‖f i x‖ ≤ 1) (m : Times ι) :
    ‖corr μ U f₀ f m‖ ≤ 1 := by
  have hb (x : X) : ‖f₀ x * tensor U f m x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (tensor_bound U b _ _)).trans (b₀ _)
  simpa only [measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hb)

theorem corr_return (hu : ∀ i, Pres μ (U i)) (h₀ : Measurable f₀)
    (b₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hf : ∀ i, Approx μ (U i) (f i)) (b : ∀ i x, ‖f i x‖ ≤ 1) :
    Tendsto (corr μ U f₀ f) (bohr ι) (𝓝 (corr μ U f₀ f 0)) := by
  have hi (m : Times ι) : Integrable (fun x => f₀ x * tensor U f m x) μ := by
    refine BM.int ⟨h₀.mul (univ.measurable_prod fun i _ =>
      (hf i).1.1.comp (hu i (m i)).measurable),1,zero_le_one,fun x => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (tensor_bound U b _ _)).trans (b₀ _)
  have lim := tendsto_finset_sum univ (fun i _ => approx_return i (hu i) (hf i))
  rw [sum_const_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) lim
  unfold corr displacement
  have ht (i : ι) := displacement_int (hu i) (hf i).1 (m i)
  rw [← integral_sub (hi m) (hi 0),← integral_finset_sum univ (fun i _ => ht i)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hi m).sub (hi 0)).norm (integrable_finset_sum _ (fun i _ => ht i)) ?_)
  intro x
  dsimp only [Pi.sub_apply]
  rw [← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (b₀ x)).trans ?_
  simp only [tensor,Pi.zero_apply,zpow_zero,Equiv.Perm.one_apply]
  exact prod_diff _ _ (fun i => b i _) (fun i => b i _) _

end Dynamics.JointRotation.Recurrence
