import Dynamics.NextTests
import Dynamics.AdvanceFullWeights

/-! Convert the uniform estimate for unit domination to a L² comparison
for every fixed domination constant, including zero. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Convergence
open Diagonal
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ls : ℕ → Times ι → ℂ}
  {ρ : ℕ → Times ι → ℝ} {C : ℝ} {f g : ι → X → ℂ}

omit [IsProbabilityMeasure μ] in
theorem raw_scale (hu : ∀ i, Pres μ (U i)) {c : ι → ℂ}
    (eq : ∀ i, f i =ᵐ[μ] c i • g i) (l : Times ι → ℂ) :
    raw l U f =ᵐ[μ] (∏ i, c i) • raw l U g := by
  have e (m : Times ι) (i : ι) : ∀ᵐ x ∂μ,
      f i ((U i ^ m i) x) = c i * g i ((U i ^ m i) x) :=
    (hu i (m i)).quasiMeasurePreserving.tendsto_ae.eventually (eq i)
  filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (e m))] with x hx
  simp only [raw,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [tensor,hx,prod_mul_distrib]
  ring

omit [MeasurableSpace X] in
theorem raw_mass (k : ℂ) (l : Times ι → ℂ) (U : ι → Equiv.Perm X)
    (f : ι → X → ℂ) (x : X) :
    raw (k • l) U f x = k * raw l U f x := by
  simp only [raw,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

omit [IsProbabilityMeasure μ] in
theorem scaled_gap (red : UniformReduction μ U ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => Real.sqrt (∫ x, ‖raw (ls n) U f x -
        raw (ls n) U (fun i => μ[f i|eigenField μ U]) x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
  let D := C+1
  have hd : 0 < D := add_pos_of_nonneg_of_pos (d 0).nonneg zero_lt_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [red f hf (ε / D) (div_pos hε hd)] with n hn
  let l := fun m => ls n m / (D:ℂ)
  have hl (m) : ‖l m‖ ≤ ρ n m := by
    rw [show l m = ls n m / (D:ℂ) from rfl,norm_div,Complex.norm_real,
      Real.norm_of_nonneg hd.le,div_le_iff₀' hd]
    exact ((d n).le m).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) ((d n).law.1 m))
  have eq : ls n = (D:ℂ) • l := by
    ext1 m
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')).symm
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _),eq,raw_mass,
    ← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hd.le,
    integral_const_mul,Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hd.le]
  rw [abs_of_nonneg (mul_nonneg hd.le (Real.sqrt_nonneg _))]
  exact (lt_div_iff₀' hd).mp (hn l hl)

theorem avg_scale {q : Times ι → ℝ} {l : Times ι → ℂ} (d : Dom q C l)
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i)) {c : ι → ℂ}
    (eq : ∀ i, f i =ᵐ[μ] c i • g i) :
    avg μ U f l = (∏ i, c i) • avg μ U g l := by
  apply Lp.ext
  filter_upwards [d.rep hu hf,d.rep hu hg,raw_scale hu eq l,
    Lp.coeFn_smul (∏ i, c i) (avg μ U g l)] with x hx hy hz hw
  simp only [hx,hz,hw,Pi.smul_apply,hy]

theorem norm_normalize (d : ∀ n, Dom (ρ n) C (ls n)) (hu : ∀ i, Pres μ (U i))
    (step : ∀ v : ι → X → ℂ, (∀ i, Measurable (v i)) → (∀ i x, ‖v i x‖ ≤ 1) →
      NormLimit μ U ls v) : StrongTest μ U ls := by
  intro y hy
  choose c v _ hv bv eq using fun i => normalize_bm (hy i)
  have hb (i) : BM (v i) := ⟨hv i,1,zero_le_one,bv i⟩
  obtain ⟨a,ha⟩ := step v hv bv
  refine ⟨(∏ i, c i) • a,?_⟩
  simp_rw [fun n => avg_scale (d n) hu hy hb (fun i => EventuallyEq.of_eq (eq i))]
  exact tendsto_const_nhds.smul ha

theorem norm_project_to (red : UniformReduction μ U ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, Measurable (f i)) (bf : ∀ i x, ‖f i x‖ ≤ 1)
    {a : Lp ℂ 2 μ} (ha : Tendsto (fun n => avg μ U (fun i => project μ U (f i)) (ls n))
      atTop (𝓝 a)) : Tendsto (fun n => avg μ U f (ls n)) atTop (𝓝 a) := by
  have hb (i) : BM (f i) := ⟨hf i,1,zero_le_one,bf i⟩
  let v := fun i => project μ U (f i)
  have hv (i) : BM (v i) := ⟨project_meas μ U _,1,zero_le_one,project_bound μ U _⟩
  have he (n) : ⇑(avg μ U v (ls n)) =ᵐ[μ]
      raw (ls n) U (fun i => μ[f i|eigenField μ U]) := by
    refine ((d n).rep hu hv).trans ?_
    have eq (i) : v i =ᵐ[μ] (1:ℂ) • (μ[f i|eigenField μ U]) := by
      rw [one_smul]
      exact project_ae U (hf i) (bf i)
    simpa only [prod_const_one,one_smul] using raw_scale hu eq (ls n)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h2 : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp ha _ h2,
    Metric.tendsto_nhds.mp (scaled_gap red d hb) _ h2] with n hn hm
  refine (dist_triangle _ (avg μ U v (ls n)) _).trans_lt ?_
  rw [dist_integral ((d n).rep hu hb) (he n)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)] at hm
  exact (add_lt_add hm hn).trans_eq (add_halves ε)

theorem norm_project (red : UniformReduction μ U ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, Measurable (f i)) (bf : ∀ i x, ‖f i x‖ ≤ 1)
    (lim : NormLimit μ U ls (fun i => project μ U (f i))) : NormLimit μ U ls f := by
  obtain ⟨a,ha⟩ := lim
  exact ⟨a,norm_project_to red d hu hf bf ha⟩

end Dynamics.JointRotation.Convergence
