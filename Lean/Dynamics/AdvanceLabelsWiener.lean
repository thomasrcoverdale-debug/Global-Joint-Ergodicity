import Dynamics.AdvanceLabelsRecurrence
import Dynamics.AdvanceDispersion

/-! # Bohr neighbourhoods of differences, by a one-shift Wiener lemma -/
noncomputable section
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate
namespace Dynamics.Joint.Strip.Labels
open Dynamics.JointRotation.Diagonal
local instance measSpectrum : MeasurableSpace Circle := borel Circle
local instance borelSpectrum : BorelSpace Circle := ⟨rfl⟩

/-- The atomless error has negligible mean-square on every translate. -/
theorem wiener_shift (ν : Measure Circle) [IsFiniteMeasure ν]
    (hn : ∀ z, ν {z} = 0) (t : ℤ) :
    Tendsto (Cesaro (fun n => ‖∫ z, wave z (t+n) ∂ν‖ ^ 2)) atTop (𝓝 0) := by
  let r (x : Circle × Circle) := x.1 * x.2⁻¹
  let g (n : ℕ) (x : Circle × Circle) := wave (r x) (t+n)
  have hr : Continuous r := continuous_fst.mul continuous_snd.inv
  have cg (n : ℕ) : Continuous (g n) := by
    simp only [g,wave,← Dynamics.JointRotation.coe_pow]
    exact continuous_subtype_val.comp (hr.zpow _)
  let F (N : ℕ) (x : Circle × Circle) := (N:ℂ)⁻¹ * ∑ n ∈ range N, g n x
  have hm (N : ℕ) : AEStronglyMeasurable (F N) (ν.prod ν) :=
    (continuous_const.mul (continuous_finset_sum _ (fun n _ => cg n))).aestronglyMeasurable
  have hb (N : ℕ) : ∀ᵐ x ∂ν.prod ν, ‖F N x‖ ≤ 1 := by
    refine ae_of_all _ fun x => ?_
    by_cases hz : N = 0
    · simp [F,hz]
    unfold F
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply (inv_mul_le_one₀ (by positivity : (0:ℝ) < N)).mpr
    exact (norm_sum_le _ _).trans (by simp [g,wave,norm_zpow])
  have hne : ∀ᵐ x : Circle × Circle ∂ν.prod ν, x.1 ≠ x.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun x : Circle × Circle => x.1 ≠ x.2)
      (isClosed_eq (show Continuous (fun x : Circle × Circle => x.1) from continuous_fst)
        continuous_snd).measurableSet.compl).mpr
    exact ae_of_all _ fun z => by simpa [ae_iff,eq_comm] using hn z
  have ht : ∀ᵐ x ∂ν.prod ν, Tendsto (fun N => F N x) atTop (𝓝 0) := by
    filter_upwards [hne] with x hx
    have h := (interval_cancels (z := r x) (mt mul_inv_eq_one.mp hx)).const_mul (wave (r x) t)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    rw [interval_fourier,mul_left_comm]
    simp only [F,g,wave,zpow_add₀ (Circle.coe_ne_zero _),zpow_natCast,mul_sum]
  have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0:ℂ))
    (fun _ => 1) hm (integrable_const _) hb ht
  rw [integral_zero] at h
  have ig (n : ℕ) : Integrable (g n) (ν.prod ν) :=
    (integrable_const (1:ℝ)).mono' (cg n).aestronglyMeasurable
      (ae_of_all _ fun x => by simp [g,wave,norm_zpow])
  have k (n : ℕ) : ∫ x, g n x ∂ν.prod ν = (↑(‖∫ z, wave z (t+n) ∂ν‖^2 : ℝ) : ℂ) := by
    simpa [corrWave,wave,g,r] using (kernel ν (t+n,0)).symm
  refine ((Complex.continuous_re.tendsto _).comp h).congr fun N => ?_
  change (∫ x, F N x ∂ν.prod ν).re = _
  unfold F
  rw [integral_const_mul,integral_finset_sum _ (fun n _ => ig n)]
  simp_rw [k]
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_comm,← div_eq_mul_inv]
  rfl

variable {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K]

/-- Return differences contain every rotation time at which the compact
part is appreciable. No density or frequency assumptions on the event. -/
theorem difference_of_spectrum (P : ℤ → Prop) (z : K)
    (G : K → ℂ) (hG : Continuous G) (h0 : G 0 ≠ 0)
    (ν : Measure Circle) [IsFiniteMeasure ν] (hn : ∀ z, ν {z} = 0)
    (zero : ∀ n : ℤ, ¬ P n → G (n • z) + (∫ a, wave a n ∂ν) = 0)
    (t : ℤ) (ht : ‖G 0‖ / 2 < ‖G (t • z)‖) :
    ∃ a b, P a ∧ P b ∧ t+b = a := by
  let V := {x | ‖G 0‖ / 2 < ‖G x‖}
  have op : IsOpen V := isOpen_lt continuous_const hG.norm
  have hp := norm_pos_iff.mpr h0
  refine difference_of_bound P z op (half_lt_self hp) Nat.one_pos
    (sq_pos_of_pos (half_pos hp)) (fun n => ‖∫ a, wave a n ∂ν‖^2)
    (fun _ => sq_nonneg _) (wiener_shift ν hn) ?_ t (by simp) ht
  intro n _ hv h
  have he := eq_neg_of_add_eq_zero_left (zero n h)
  change ‖G 0‖ / 2 < ‖G (n • z)‖ at hv
  rw [he,norm_neg] at hv
  exact pow_le_pow_left₀ (half_pos hp).le hv.le 2

end Dynamics.Joint.Strip.Labels
