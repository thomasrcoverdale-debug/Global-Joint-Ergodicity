import Dynamics.JKernel
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable [MeasurableSpace X]

theorem exchange [Countable A] {μ : Measure X} [IsFiniteMeasure μ]
    {q : A → ℝ} (hq : prob q) (F : A → X → ℂ)
    (hf : ∀ m, Measurable (F m)) {C : ℝ} (hb : ∀ m x, ‖F m x‖ ≤ C) :
    expect q (fun m => ∫ x, F m x ∂μ) = ∫ x, expect q (fun m => F m x) ∂μ := by
  let f := fun m x => (q m : ℂ) * F m x
  have le (m : A) (x : X) : ‖f m x‖ ≤ q m * C := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq.1 m)]
    exact mul_le_mul_of_nonneg_left (hb _ _) (hq.1 _)
  have hint (m : A) : Integrable (f m) μ :=
    (integrable_const (q m * C)).mono' (measurable_const.mul (hf m)).aestronglyMeasurable
      (Eventually.of_forall (le m))
  have sm : Summable fun m => ∫ x, ‖f m x‖ ∂μ := by
    refine Summable.of_norm_bounded _ ((hq.2.mul_right C).mul_right (μ.real Set.univ)).summable ?_
    intro m
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall (fun x => by simpa using le m x)
  have ht := integral_tsum_of_summable_integral_norm hint sm
  simpa only [f,integral_const_mul,expect] using ht

def covariance (μ : Measure X) (F : A → X → ℂ) (c : ℂ) (p : A × A) : ℂ :=
  ∫ x, (F p.1 x - c) * conj (F p.2 x - c) ∂μ


theorem square_identity [Countable A] {μ : Measure X} [IsFiniteMeasure μ]
    {q : A → ℝ} (hq : prob q) {F : A → X → ℂ}
    (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1) (c : ℂ) :
    expect (twice q) (covariance μ F c) =
    ((∫ x, ‖expect q (fun m => F m x) - c‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  let G := fun m x => F m x - c
  have bound m x : ‖G m x‖ ≤ 1 + ‖c‖ := (norm_sub_le _ _).trans (add_le_add_right (hb m x) _)
  have bd m x : ‖conj (G m x)‖ ≤ 1 + ‖c‖ := by simpa using bound m x
  let H := fun (p : A × A) x => G p.1 x * conj (G p.2 x)
  have mh (p : A × A) : Measurable (H p) :=
    ((hf _).sub measurable_const).mul
      (Complex.continuous_conj.measurable.comp ((hf _).sub measurable_const))
  have bh p x : ‖H p x‖ ≤ (1 + ‖c‖) * (1 + ‖c‖) :=
    (norm_mul_le _ _).trans (mul_le_mul (bound _ _) (bd _ _) (norm_nonneg _) (by positivity))
  refine (exchange (μ := μ) (double_prob hq) H mh bh).trans ?_
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ)
    (f := fun x => ‖expect q (fun m => F m x) - c‖ ^ 2))
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro x
  have eq : expect q (fun m => G m x) = expect q (fun m => F m x) - c := by
    have s := (bounded_sum hq (f := fun m => F m x) (fun m => hb m x)).1.of_norm
    have hs := (Complex.hasSum_ofReal.mpr hq.2).mul_right c
    simp only [expect, G, mul_sub,s.tsum_sub hs.summable,hs.tsum_eq, Complex.ofReal_one,
      one_mul]
  have eq' : expect q (fun m => conj (G m x)) = conj (expect q (fun m => G m x)) := by
    simp only [expect, Complex.conj_tsum, map_mul, Complex.conj_ofReal]
  refine (product_expect hq (f := fun m => G m x) (g := fun m => conj (G m x))
      (fun m => bound m x) (fun m => bd m x)).trans ?_
  rw [eq',eq,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem measurable_iter (U : Equiv.Perm X) (hu : Measurable U) (hi : Measurable ⇑U⁻¹)
    (n : ℤ) : Measurable ⇑(U ^ n) := by
  have hp (V : Equiv.Perm X) (hv : Measurable V) (k : ℕ) : Measurable ⇑(V ^ k) := by
    induction k with
    | zero => rw [pow_zero]; exact measurable_id
    | succ k ih => rw [pow_succ]; exact ih.comp hv
  cases n with
  | ofNat k => simpa using hp U hu k
  | negSucc k =>
    rw [zpow_negSucc,←inv_pow]
    exact hp U⁻¹ hi _

def tensor (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (m : Times ι) (x : X) :=
  ∏ i, f i ((U i ^ m i) x)
def tensorMean (μ : Measure X) (f : ι → X → ℂ) := ∏ i, ∫ x, f i x ∂μ
omit [MeasurableSpace X] in
theorem tensor_bound {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
    (hb : ∀ i x, ‖f i x‖ ≤ 1) (m : Times ι) (x : X) : ‖tensor U f m x‖ ≤ 1 := by
  rw [tensor,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i _)

theorem tensor_measurable {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
    (hu : ∀ i, Measurable ⇑(U i)) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (hf : ∀ i, Measurable (f i)) (m : Times ι) : Measurable (tensor U f m) :=
  Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_iter _ (hu i) (hi i) (m i)))

end Dynamics.JointRotation






