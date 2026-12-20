import Dynamics.JDouble
import Dynamics.JJoinChoice
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip

theorem rms {q u : A → ℝ} (hq : prob q) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    mean q u ^ 2 ≤ mean q (fun x => u x ^ 2) := by
  have hv x : u x ^ 2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (hu x).1 (hu x).2⟩
  let c := mean q u
  have sm := (weighted (q := q) hq hu).1
  have sq := (weighted (q := q) hq hv).1
  have s := hq.2.mul_right (c^2)
  have hle : (∑' x, q x * u x * (2*c)) ≤ ∑' x, (q x * u x ^ 2 + q x * c^2) := by
    refine (sm.mul_right _).tsum_le_tsum ?_ (sq.add s.summable)
    intro x
    nlinarith [mul_nonneg (hq.1 x) (sq_nonneg (u x-c))]
  rw [tsum_mul_right,sq.tsum_add s.summable,s.tsum_eq] at hle
  change c^2 ≤ _
  change c * (2*c) ≤ mean q (fun x => u x ^ 2) + 1 * c ^ 2 at hle
  linarith

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
def energy (μ : Measure X) (q : A → ℝ) (F : A → X → ℂ) :=
  mean (twice q) (fun p => ‖covariance μ F 0 p‖ ^ 2)
def wError (μ : Measure X) (q : A → ℝ) (F : A → X → ℂ) (w : A → ℂ) :=
  ∫ x, ‖expect q (fun m => w m * F m x)‖ ^ 2 ∂μ

theorem corr_norm {F : A → X → ℂ} (hb : ∀ m x, ‖F m x‖ ≤ 1) (p : A × A) :
    ‖covariance μ F 0 p‖ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨norm_nonneg _,?_⟩
  have hh : ∀ x, ‖(F p.1 x - 0) * conj (F p.2 x - 0)‖ ≤ 1 := by
    intro x
    simp only [sub_zero,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hb _ _) (norm_nonneg _) (hb _ _)
  simpa [covariance] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hh)

theorem weight_fourth [Countable A] {q : A → ℝ} (hq : prob q)
    {F : A → X → ℂ} (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1)
    (w : A → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1) :
    wError μ q F w ^ 2 ≤ energy μ q F := by
  let G := fun m x => w m * F m x
  have mg m : Measurable (G m) := measurable_const.mul (hf m)
  have bg m x : ‖G m x‖ ≤ 1 := by
    unfold G
    rw [norm_mul]
    exact mul_le_one₀ (hw _) (norm_nonneg _) (hb _ _)
  have hsq : expect (twice q) (covariance μ G 0) = (wError μ q F w : ℂ) := by
    simpa only [sub_zero] using square_identity (μ := μ) hq mg bg 0
  have nz : 0 ≤ wError μ q F w := integral_nonneg fun _ => sq_nonneg _
  have cmp (p : A × A) : ‖covariance μ G 0 p‖ ≤ ‖covariance μ F 0 p‖ := by
    have e : covariance μ G 0 p = w p.1 * conj (w p.2) * covariance μ F 0 p := by
      unfold covariance
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp [G]
      ring
    rw [e,norm_mul,norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hw _) (norm_nonneg _) (hw _))
  have hq' := double_prob hq
  have sm := (weighted hq' (corr_norm (μ := μ) hb)).1
  have le (p : A × A) : ‖(twice q p : ℂ) * covariance μ G 0 p‖ ≤
      twice q p * ‖covariance μ F 0 p‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq'.1 p)]
    exact mul_le_mul_of_nonneg_left (cmp p) (hq'.1 p)
  have s := (Summable.of_norm_bounded _ sm le).norm
  have hm : wError μ q F w ≤ mean (twice q) (fun p => ‖covariance μ F 0 p‖) := by
    have h' := (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum le sm)
    change ‖expect _ _‖ ≤ _ at h'
    rwa [hsq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nz] at h'
  exact (pow_le_pow_left₀ nz hm 2).trans (rms hq' (corr_norm hb))

theorem uniform_weights [Countable A] {ρ : ℕ → A → ℝ} (h : ∀ n, prob (ρ n))
    {F : A → X → ℂ} (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1)
    (he : Tendsto (fun n => energy μ (ρ n) F) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w : A → ℂ, (∀ m, ‖w m‖ ≤ 1) →
      wError μ (ρ n) F w < ε := by
  filter_upwards [he.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn w hw
  have lt := (weight_fourth (μ := μ) (h n) hf hb w hw).trans_lt hn
  nlinarith
end Dynamics.JointRotation

