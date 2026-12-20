import Dynamics.AdvanceDiagonal
import Dynamics.JoinPure

/-! Weighted reduction for a marked observable via ordinary convergence
of translated differences. All auxiliary measures live on the integers,
independently of the sampling sequence and of the scalar weights. -/

open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Diagonal
open Dynamics.Joint.Strip Join

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ} {T : Equiv.Perm X}

def diff (T : Equiv.Perm X) (f : ι → X → ℂ) (b : ℤ × ℤ) (j : ι) (x : X) : ℂ :=
  f j ((T^b.1) x) * conj (f j ((T^b.2) x))

/-- The marked input has shifts with arbitrarily small mean squared correlations. -/
def Dispersed (μ : Measure X) (T : Equiv.Perm X) (g : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℤ → ℝ, prob q ∧
    mean (twice q) (fun b =>
      ‖∫ x, g ((T^b.1) x) * conj (g ((T^b.2) x)) ∂μ‖^2) < ε

omit [Fintype ι] [MeasurableSpace X] in
theorem diff_bound (T : Equiv.Perm X) (hb : ∀ j x, ‖f j x‖ ≤ 1) (b : ℤ × ℤ) (j : ι) (x : X) :
    ‖diff T f b j x‖ ≤ 1 := by
  rw [diff,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (hb _ _) (norm_nonneg _) (hb _ _)

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem diff_bm (ht : Pres μ T) (hf : ∀ i, Measurable (f i)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (b : ℤ × ℤ) (j : ι) : BM (diff T f b j) :=
  ⟨((hf j).comp (ht b.1).measurable).mul
    (Complex.continuous_conj.measurable.comp ((hf j).comp (ht b.2).measurable)),
    1,zero_le_one,diff_bound T hb b j⟩

def shifted (U : ι → Equiv.Perm X) (T : Equiv.Perm X) (f : ι → X → ℂ)
    (p : PairTimes ι) (k : ℤ) (x : X) :=
  tensor U f p.1 ((T^k) x) * conj (tensor U f p.2 ((T^k) x))

omit [MeasurableSpace X] in
theorem shifted_bound (U : ι → Equiv.Perm X) (T : Equiv.Perm X)
    (hb : ∀ i x, ‖f i x‖ ≤ 1) (p : PairTimes ι) (k : ℤ) (x : X) :
    ‖shifted U T f p k x‖ ≤ 1 := by
  rw [shifted,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (tensor_bound hb _ _) (norm_nonneg _) (tensor_bound hb _ _)

omit [MeasurableSpace X] in
theorem move_diff (co : ∀ j, Commute T (U j)) (v : ι → X → ℂ)
    (b : ℤ × ℤ) (m : Times ι) (x : X) :
    tensor U (diff T v b) m x =
      tensor U v m ((T^b.1) x) * conj (tensor U v m ((T^b.2) x)) := by
  rw [tensor,tensor,tensor,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  simp only [diff,← Equiv.Perm.mul_apply,((co j).zpow_zpow b.1 (m j)).eq,
    ((co j).zpow_zpow b.2 (m j)).eq]

omit [IsProbabilityMeasure μ] in
theorem covariance_diff (μ : Measure X) (co : ∀ j, Commute T (U j)) (v : ι → X → ℂ)
    (b : ℤ × ℤ) (p : PairTimes ι) :
    covariance μ (shifted U T v p) 0 b =
      values μ U univ (Sum.elim (diff T v b) (diff T v b.swap)) p := by
  apply integral_congr_ae
  filter_upwards with x
  have e : Sum.elim (diff T v b) (diff T v b.swap) =
      split (diff T v b) (diff T v b) := by
    funext j y
    cases j <;> simp [split,diff,mul_comm]
  rw [e,split_row,move_diff co,move_diff co]
  simp only [shifted,sub_zero,map_mul,starRingEnd_apply,star_star]
  ring

/-- Ordinary convergence on differences controls the entire squared
correlation kernel, via the same sampling law. -/
theorem diff_limit (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (ht : Pres μ T) (co : ∀ j, Commute T (U j))
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hd : ∀ b, Good μ ρ U (diff T f b)) (b : ℤ × ℤ) :
    Tendsto (fun n => expect (twice (ρ n)) (fun p => covariance μ (shifted U T f p) 0 b))
      atTop (𝓝 ((‖target μ (diff T f b)‖ ^ 2 : ℝ) : ℂ)) := by
  have h := pair_limit hl hu (diff_bm ht hf hb b) (diff_bm ht hf hb b.swap)
    (diff_bound T hb b) (diff_bound T hb b.swap) (hd b) (hd b.swap)
  have rev (j : ι) : diff T f b.swap j = fun x => conj (diff T f b j x) := by
    funext x
    simp [diff,mul_comm]
  have e : product μ univ (Sum.elim (diff T f b) (diff T f b.swap)) =
      (↑(‖target μ (diff T f b)‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [product,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
      rev,integral_conj,target,map_prod]
  rw [e] at h
  exact h.congr (fun n => congrArg (expect (twice (ρ n)))
    (funext (fun p => (covariance_diff μ co f b p).symm)))

theorem energy_limit (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (ht : Pres μ T) (co : ∀ j, Commute T (U j))
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hd : ∀ b, Good μ ρ U (diff T f b))
    (i : ι) (hdisp : Dispersed μ T (f i)) :
    Tendsto (fun n => energy μ (ρ n) (tensor U f)) atTop (𝓝 0) := by
  classical
  have hmi (j) : Measurable ⇑(U j) := by simpa using (hu j 1).measurable
  have hin (j) : Measurable ⇑(U j)⁻¹ := by simpa using (hu j (-1)).measurable
  have hm := tensor_measurable hmi hin hf
  let G := shifted U T f
  have mg (p : PairTimes ι) (b : ℤ) : Measurable (G p b) :=
    ((hm _).comp (ht b).measurable).mul
      (Complex.continuous_conj.measurable.comp ((hm _).comp (ht b).measurable))
  have bg : ∀ p b x, ‖G p b x‖ ≤ 1 := shifted_bound U T hb
  have inv (p : PairTimes ι) (b : ℤ) : (∫ x, G p b x ∂μ) = covariance μ (tensor U f) 0 p := by
    simpa only [G,shifted,covariance,sub_zero] using pres_integral_complex μ ht b
      (fun x => tensor U f p.1 x * conj (tensor U f p.2 x))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨q,hq,hsmall⟩ := hdisp ε hε
  let D (b : ℤ × ℤ) := ‖target μ (diff T f b)‖^2
  let c (b : ℤ × ℤ) (j : ι) := ‖∫ x, diff T f b j x ∂μ‖
  have cb (b j) : c b j ≤ 1 := by
    simpa [c] using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all μ (diff_bound T hb b j))
  have cn (b j) : 0 ≤ c b j := norm_nonneg _
  have le (b) : D b ≤ c b i ^ 2 := by
    unfold D target
    rw [norm_prod]
    apply pow_le_pow_left₀ (prod_nonneg fun j _ => cn b j)
    change ∏ j, c b j ≤ c b i
    rw [← mul_prod_erase univ _ (mem_univ i)]
    exact mul_le_of_le_one_right (cn _ _) (prod_le_one (fun _ _ => cn _ _) (fun _ _ => cb _ _))
  have dq := double_prob hq
  have cc b : c b i ^ 2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ (cn _ _) (cb _ _)⟩
  have dd b : D b ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,(le b).trans (cc b).2⟩
  have lt : mean (twice q) D < ε :=
    lt_of_le_of_lt ((weighted dq dd).1.tsum_le_tsum
      (fun b => mul_le_mul_of_nonneg_left (le b) (dq.1 b)) (weighted dq cc).1) hsmall
  let L (n : ℕ) (b : ℤ × ℤ) :=
    expect (twice (ρ n)) (fun p => covariance μ (G p) 0 b)
  have lb (n b) : ‖L n b‖ ≤ 1 :=
    (bounded_sum (double_prob (q := ρ n) (hl n)) (f := fun p => covariance μ (G p) 0 b)
      (fun p => (corr_norm (bg p) b).2)).2
  have lim := limit dq (f := L) (g := fun b => (D b : ℂ)) lb (diff_limit hl hu ht co hf hb hd)
  rw [real_expect] at lim
  have re := (Complex.continuous_re.tendsto _).comp lim
  rw [Complex.ofReal_re] at re
  filter_upwards [re.eventually (gt_mem_nhds lt)] with n hn
  have lo : 0 ≤ energy μ (ρ n) (tensor U f) :=
    tsum_nonneg fun p => mul_nonneg ((double_prob (q := ρ n) (hl n)).1 p) (sq_nonneg _)
  rw [dist_zero_right,Real.norm_of_nonneg lo]
  exact lt_of_le_of_lt (diagonal_bound (q := ρ n) (hl n) hq (tensor_bound hb) mg bg inv) hn

end Dynamics.JointRotation.Diagonal
