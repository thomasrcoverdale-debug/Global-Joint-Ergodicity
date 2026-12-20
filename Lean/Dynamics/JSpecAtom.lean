import Dynamics.JSpecBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation

local instance measJSpecAtom : MeasurableSpace Circle := borel Circle
local instance borelJSpecAtom : BorelSpace Circle := ⟨rfl⟩
/-- The Cesàro means of the Fourier coefficients on the first axis
recover the mass of the entire vertical fibre above one. -/
theorem plane_fiber_limit (μ : Measure Bi) [IsFiniteMeasure μ] :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹) * ∑ n ∈ Finset.range N,
      ∫ θ, plane θ (n,0) ∂μ) atTop (𝓝 (μ.real {θ | θ.1 = 1} : ℂ)) := by
  let S : Set Bi := {θ | θ.1 = 1}
  have hs : MeasurableSet S := (isClosed_eq continuous_fst continuous_const).measurableSet
  let F := fun N : ℕ => fun θ : Bi =>
    (N:ℂ)⁻¹ * ∑ n ∈ Finset.range N, (θ.1 : ℂ) ^ n
  have hc (n : ℕ) : Continuous (fun θ : Bi => (θ.1:ℂ) ^ n) :=
    (continuous_subtype_val.comp continuous_fst).pow n
  have hm (N : ℕ) : AEStronglyMeasurable (F N) μ :=
    (continuous_const.mul (continuous_finset_sum _ (fun n _ => hc n))).aestronglyMeasurable
  have hb (N : ℕ) : ∀ᵐ θ ∂μ, ‖F N θ‖ ≤ 1 := by
    refine ae_of_all μ fun θ => ?_
    by_cases hz : N = 0
    · simp [F,hz]
    unfold F
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply (inv_mul_le_one₀ (by positivity : (0:ℝ) < N)).mpr
    exact (norm_sum_le _ _).trans (by simp)
  have hl : ∀ᵐ θ ∂μ, Tendsto (fun N => F N θ) atTop
      (𝓝 (S.indicator (fun _ => (1:ℂ)) θ)) := by
    refine ae_of_all μ fun θ => ?_
    by_cases h : θ.1 = 1
    · rw [Set.indicator_of_mem (show θ ∈ S from h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
      simp [F,h,hn.ne']
    · rw [Set.indicator_of_not_mem (show θ ∉ S from h)]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) ?_
        (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖(θ.1:ℂ) - 1‖))
      intro N
      unfold F
      rw [geom_sum_eq (mt Circle.coe_eq_one.mp h),norm_mul,norm_inv,Complex.norm_natCast,
        norm_div,mul_comm,← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := S.indicator (fun _ => (1:ℂ))) (fun _ => 1) hm (integrable_const _) hb hl
  rw [integral_indicator_const _ hs,Complex.real_smul,mul_one] at hlim
  refine hlim.congr fun N => ?_
  have hi (n : ℕ) : Integrable (fun θ : Bi => (θ.1:ℂ) ^ n) μ :=
    (integrable_const (1:ℝ)).mono' (hc n).aestronglyMeasurable (ae_of_all _ fun _ => by simp)
  unfold F
  rw [integral_const_mul,integral_finset_sum _ (fun n _ => hi n)]
  simp only [plane,zpow_natCast,zpow_zero,mul_one]

theorem plane_no_atom (μ : Measure Bi) [IsFiniteMeasure μ]
    (h : Tendsto (fun N : ℕ => ((N:ℂ)⁻¹) * ∑ n ∈ Finset.range N,
      ∫ θ, plane θ (n,0) ∂μ) atTop (𝓝 0)) : μ {1} = 0 := by
  have h₀ := tendsto_nhds_unique (plane_fiber_limit μ) h
  rw [Complex.ofReal_eq_zero,measureReal_eq_zero_iff] at h₀
  exact measure_mono_null (Set.singleton_subset_iff.mpr (show (1:Bi) ∈ {θ : Bi | θ.1 = 1} from rfl)) h₀

end Dynamics.JointRotation
