import Dynamics.JAffine
import Dynamics.JASpan
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K G M : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm K} {f : ι → K → ℂ}

omit [IsProbabilityMeasure μ] in
theorem Good.scale_slots (h : Good μ ρ U f) (c : ι → ℂ) :
    Good μ ρ U (fun i x => c i * f i x) := by
  let C := ∏ i, c i
  have av (n) (x) : average (ρ n) U (fun i x => c i * f i x) x =
      C * average (ρ n) U f x := by
    unfold average
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by rw [Finset.prod_mul_distrib,mul_left_comm]
  have tar : target μ (fun i x => c i * f i x) = C * target μ f := by
    unfold target
    simp only [integral_const_mul,Finset.prod_mul_distrib]
    rfl
  unfold Good err at *
  simp only [av,tar,← mul_sub,norm_mul,integral_const_mul]
  simpa using h.const_mul ‖C‖

theorem first_second (g : K → ℂ) (hg : BM g) :
    (∫ x, ‖g x‖ ∂μ)^2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  let r := ∫ x, ‖g x‖ ∂μ
  obtain ⟨hm,B,hn,hB⟩ := hg
  have hi : Integrable (fun x => ‖g x‖) μ :=
    ((integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all μ hB)).norm
  have h2 : Integrable (fun x => ‖g x‖^2) μ :=
    (integrable_const (B^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all μ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; exact hB x)
  have h := integral_mono (hi.const_mul (2*r)) (h2.add (integrable_const (r^2)))
    (fun x => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g x‖-r)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add h2 (integrable_const _),integral_const,
    show μ.real Set.univ = 1 by simp [measureReal_def],one_smul] at h
  change 2*r*r ≤ _ at h
  change r^2 ≤ _
  nlinarith

theorem good_of_square (h : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, BM (f i)) (ht : target μ f = 0)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      wError μ (ρ n) (tensor U f) (fun _ => 1) < ε) : Good μ ρ U f := by
  rw [Good,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw _ (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (err_ge ..),err]
  simp only [ht,sub_zero]
  have l := first_second (μ := μ) _ ((h n).bm hu hf)
  simp only [wError,expect,one_mul,tensor] at hn
  have a := lt_of_le_of_lt l hn
  nlinarith

end Dynamics.JointRotation


