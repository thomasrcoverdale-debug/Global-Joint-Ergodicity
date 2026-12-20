import Dynamics.JRotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Bounded measurable representative. -/
def BM (f : X → ℂ) : Prop := Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C

theorem BM.int {f : X → ℂ} (h : BM f) : Integrable f μ := by
  obtain ⟨hf,C,_,hC⟩ := h
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all μ hC)

theorem BM.add {f g : X → ℂ} (h : BM f) (k : BM g) : BM (f + g) := by
  obtain ⟨hf,C,hc,hC⟩ := h
  obtain ⟨hg,D,hd,hD⟩ := k
  exact ⟨hf.add hg,C+D,add_nonneg hc hd, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem BM.sub {f g : X → ℂ} (h : BM f) (k : BM g) : BM (f - g) := by
  obtain ⟨hf,C,hc,hC⟩ := h
  obtain ⟨hg,D,hd,hD⟩ := k
  exact ⟨hf.sub hg,C+D,add_nonneg hc hd, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

/-- All signed iterates preserve the probability measure. -/
def Pres (μ : Measure X) (U : Equiv.Perm X) : Prop :=
  ∀ n : ℤ, MeasurePreserving ⇑(U ^ n) μ μ

omit [IsProbabilityMeasure μ] in
theorem Pres.of_ergodic {U : Equiv.Perm X} (h : Ergodic U μ) (hi : Measurable ⇑U⁻¹) :
    Pres μ U := by
  let e : X ≃ᵐ X := ⟨U,h.toMeasurePreserving.measurable,hi⟩
  intro n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact h.toMeasurePreserving.iterate n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact (MeasurePreserving.symm e h.toMeasurePreserving).iterate _

omit [IsProbabilityMeasure μ] in
theorem Pres.integral {U : Equiv.Perm X} (h : Pres μ U) (n : ℤ) (g : X → ℝ) :
    (∫ x, g ((U ^ n) x) ∂μ) = ∫ x, g x ∂μ := by
  let e : X ≃ᵐ X := ⟨U ^ n,(h n).measurable, by
    change Measurable ⇑(U ^ n)⁻¹
    rw [← zpow_neg]
    exact (h _).measurable⟩
  exact (h n).integral_comp e.measurableEmbedding g

variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

omit [MeasurableSpace X] in
theorem Law.sum_bound (h : Law r) {B : ι → ℝ}
    (hb : ∀ i X, ‖f i X‖ ≤ B i) (U : ι → Equiv.Perm X) (x : X) :
    Summable (fun m : ι → ℤ => (r m : ℂ) * ∏ i, f i ((U i ^ m i) x)) ∧
      ‖average r U f x‖ ≤ ∏ i, B i := by
  let w := fun m : ι → ℤ => (r m : ℂ) * ∏ i, f i ((U i ^ m i) x)
  have hw (m) : ‖w m‖ ≤ r m * ∏ i, B i := by
    unfold w
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.1 m),
      norm_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i _)) (h.1 _)
  have hs : Summable w := Summable.of_norm_bounded _ (h.2.summable.mul_right _) hw
  have ht := hs.norm.tsum_le_tsum hw (h.2.summable.mul_right _)
  rw [tsum_mul_right, h.2.tsum_eq, one_mul] at ht
  exact ⟨hs,(norm_tsum_le_tsum_norm hs.norm).trans ht⟩

theorem Law.summable (h : Law r) (hf : ∀ i, BM (f i)) (U : ι → Equiv.Perm X) (x : X) :
    Summable (fun m : ι → ℤ => (r m : ℂ) * ∏ i, f i ((U i ^ m i) x)) := by
  choose B _ hb using fun i => (hf i).2
  exact (h.sum_bound hb U x).1

omit [IsProbabilityMeasure μ] in
theorem Law.bm (h : Law r) (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, BM (f i)) :
    BM (average r U f) := by
  choose B hb hB using fun i => (hf i).2
  refine ⟨?_,∏ i, B i,Finset.prod_nonneg (fun i _ => hb i),fun x => (h.sum_bound hB U x).2⟩
  have hm (m : ι → ℤ) : Measurable (fun x => (r m : ℂ) * ∏ i, f i ((U i ^ m i) x)) :=
    measurable_const.mul (Finset.univ.measurable_prod fun i _ =>
      (hf i).1.comp (hu i (m i)).measurable)
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (ι → ℤ)))
    (fun s => s.measurable_sum (fun m _ => hm m)) (tendsto_pi_nhds.mpr
      (fun x => (h.summable hf U x).hasSum))

def target (μ : Measure X) (f : ι → X → ℂ) : ℂ := ∏ i, ∫ x, f i x ∂μ

def err (μ : Measure X) (r : (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) : ℝ :=
  ∫ x, ‖average r U f x - target μ f‖ ∂μ

theorem err_ge (μ : Measure X) (r : (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) :
    0 ≤ err μ r U f := integral_nonneg fun _ => norm_nonneg _

theorem Law.int (h : Law r) (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, BM (f i)) :
    Integrable (fun x => ‖average r U f x - target μ f‖) μ :=
  ((h.bm hu hf).int.sub (integrable_const _)).norm

