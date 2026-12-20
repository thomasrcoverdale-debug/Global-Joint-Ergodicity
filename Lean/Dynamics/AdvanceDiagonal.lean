import Dynamics.JWeighted
import Dynamics.JRotationBM
import Mathlib.Analysis.Normed.Group.Tannery

/-! Diagonal averaging for the weighted estimate. An auxiliary probability on
integer shifts can have arbitrary support. The only cancellation tests below
are *unweighted* tests on fixed differences of the original functions. -/

open Filter MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Diagonal
open Dynamics.Joint.Strip

variable {A B X : Type}

theorem swap {a : A → ℝ} {b : B → ℝ} (ha : prob a) (hb : prob b)
    {f : A → B → ℂ} (hf : ∀ i j, ‖f i j‖ ≤ 1) :
    expect a (fun i => expect b (f i)) = expect b (fun j => expect a (fun i => f i j)) := by
  have s : Summable (Function.uncurry (fun i j => (a i : ℂ) * ((b j : ℂ) * f i j))) := by
    apply Summable.of_norm_bounded _ (ha.2.summable.mul_of_nonneg hb.2.summable ha.1 hb.1)
    rintro ⟨i,j⟩
    simp only [Function.uncurry_apply_pair,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (ha.1 i),Real.norm_of_nonneg (hb.1 j)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hb.1 j) (hf i j)) (ha.1 i)
  simp only [expect,← tsum_mul_left]
  rw [← s.tsum_comm]
  exact tsum_congr fun j => tsum_congr fun i => mul_left_comm _ _ _

theorem limit {a : A → ℝ} (ha : prob a) {f : ℕ → A → ℂ} {g : A → ℂ}
    (hf : ∀ n i, ‖f n i‖ ≤ 1) (ht : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => expect a (f n)) atTop (𝓝 (expect a g)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n i => (a i : ℂ) * f n i) (g := fun i => (a i : ℂ) * g i)
    ha.2.summable (fun i => (ht i).const_mul _) (Eventually.of_forall fun n i => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha.1 i)]
  exact mul_le_of_le_one_right (ha.1 i) (hf n i)

theorem real_expect (a : A → ℝ) (g : A → ℝ) :
    expect a (fun i => (g i : ℂ)) = (mean a g : ℂ) := by
  simp only [expect,mean,Complex.ofReal_tsum,Complex.ofReal_mul]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Jensen for a complex scalar mean, by integration of the squared deviation. -/
theorem scalar (g : X → ℂ) (hm : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ x, g x ∂μ‖^2 ≤ ∫ x, ‖g x‖^2 ∂μ := by
  have hg : BM g := ⟨hm,1,zero_le_one,hb⟩
  have hi : Integrable (fun x => ‖g x‖^2) μ :=
    (integrable_const (1:ℝ)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all μ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (norm_nonneg _) (hb x))
  let r := ∫ x, ‖g x‖ ∂μ
  have h := integral_mono ((hg.int (μ := μ)).norm.const_mul (2*r)) (hi.add (integrable_const (r^2)))
    (fun x => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g x‖-r)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,
    show μ.real Set.univ = 1 by simp [measureReal_def],one_smul] at h
  change 2*r*r ≤ _ at h
  have e : r^2 ≤ ∫ x, ‖g x‖^2 ∂μ := by nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2).trans e

/-- Every translate has the same integral. Average over shifts before taking
the norm, then expand the square using an independent pair of shifts. -/
theorem scalar_shift [Countable B] {q : B → ℝ} (hq : prob q)
    {G : B → X → ℂ} (hg : ∀ b, Measurable (G b)) (bg : ∀ b x, ‖G b x‖ ≤ 1)
    {c : ℂ} (hc : ∀ b, (∫ x, G b x ∂μ) = c) :
    ‖c‖^2 ≤ (expect (twice q) (covariance μ G 0)).re := by
  let g := fun x => expect q (fun b => G b x)
  have hm : Measurable g := by
    refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset B))
      (fun s => s.measurable_sum (f := fun b x => (q b : ℂ) * G b x) (fun b _ => measurable_const.mul (hg b))) ?_
    exact tendsto_pi_nhds.mpr (fun x =>
      (bounded_sum hq (f := fun b => G b x) (fun b => bg b x)).1.of_norm.hasSum)
  have h : (∫ x, g x ∂μ) = c := by
    rw [show (∫ x, g x ∂μ) = _ from (exchange (μ := μ) hq G hg bg).symm]
    simp only [hc,expect,tsum_mul_right,← Complex.ofReal_tsum,hq.2.tsum_eq,
      Complex.ofReal_one,one_mul]
  rw [square_identity (μ := μ) hq hg bg 0,Complex.ofReal_re]
  simp only [sub_zero]
  rw [← h]
  exact scalar g hm (fun x => (bounded_sum hq (f := fun b => G b x) (fun b => bg b x)).2)

/-- Doubled layout q, independent shift law r. The two independent
doublings are interchanged without a finite-support restriction. -/
theorem diagonal_bound [Countable B] {q : A → ℝ} (hq : prob q)
    {r : B → ℝ} (hr : prob r) {F : A → X → ℂ} (hb : ∀ a x, ‖F a x‖ ≤ 1)
    {G : A × A → B → X → ℂ}
    (hg : ∀ p b, Measurable (G p b)) (bg : ∀ p b x, ‖G p b x‖ ≤ 1)
    (hc : ∀ p b, (∫ x, G p b x ∂μ) = covariance μ F 0 p) :
    energy μ q F ≤ (expect (twice r) (fun b =>
      expect (twice q) (fun p => covariance μ (G p) 0 b))).re := by
  have hq' := double_prob hq
  have hr' := double_prob hr
  have bd p b := (corr_norm (μ := μ) (bg p) b).2
  rw [← swap hq' hr' (f := fun p => covariance μ (G p) 0) bd]
  have s := (bounded_sum hq' (f := fun p => expect (twice r) (covariance μ (G p) 0))
    (fun p => (bounded_sum hr' (bd p)).2)).1.of_norm
  have t := (weighted hq' (u := fun p => ‖covariance μ F 0 p‖^2)
    (fun p => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (corr_norm hb p).2⟩)).1
  rw [expect,Complex.re_tsum s]
  refine t.tsum_le_tsum ?_ (Complex.hasSum_re s.hasSum).summable
  intro p
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (scalar_shift hr (hg p) (bg p) (hc p)) (hq'.1 _)

end Dynamics.JointRotation.Diagonal
