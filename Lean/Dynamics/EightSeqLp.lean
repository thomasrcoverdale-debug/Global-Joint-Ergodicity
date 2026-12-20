import Dynamics.EightSeqStandard

/-! # Sequence averages as finite sums of elements of L²

The inputs are elements of L∞. Pointwise products use representatives,
with square integrability proved before constructing their L² classes.
All changes of representatives are simultaneous in the integer times. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
variable {ι X : Type} [Fintype ι] (a : ι → ℕ → ℤ)
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} (hu : ∀ i, Pres μ (U i))

omit [IsProbabilityMeasure μ] in
theorem essential_of_class (F : Lp ℂ ∞ μ) : EssentialTest μ F := by
  have b : eLpNormEssSup F μ ≠ ∞ := by
    simpa only [eLpNorm_exponent_top] using (Lp.memLp F).2.ne
  refine ⟨(Lp.aestronglyMeasurable F).aemeasurable,_, ENNReal.toReal_nonneg (a := eLpNormEssSup F μ),?_⟩
  filter_upwards [enorm_ae_le_eLpNormEssSup F μ] with x hx
  simpa only [toReal_enorm] using ENNReal.toReal_mono b hx

omit [IsProbabilityMeasure μ] in
theorem class_of_essential {f : X → ℂ} (h : EssentialTest μ f) :
    ∃ F : Lp ℂ ∞ μ, f =ᵐ[μ] F := by
  obtain ⟨hf,C,_,hc⟩ := h
  have htop := memLp_top_of_bound hf.aestronglyMeasurable C hc
  exact ⟨htop.toLp f,htop.coeFn_toLp.symm⟩

include hu in
theorem row_mem (F : ι → Lp ℂ ∞ μ) (n : ℕ) :
    MemLp (fun x => ∏ i, F i ((U i ^ (a i (n+1))) x)) 2 μ := by
  choose B _ hB using fun i => (essential_of_class (F i)).2
  refine MemLp.of_bound (univ.measurable_prod (fun i _ => (Lp.stronglyMeasurable (F i)).measurable.comp
    (hu i (a i (n+1))).measurable)).aestronglyMeasurable (∏ i, B i) ?_
  filter_upwards [ae_all_iff.mpr fun i =>
    (hu i (a i (n+1))).quasiMeasurePreserving.ae (hB i)] with x hx
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)

def rowClass (F : ι → Lp ℂ ∞ μ) (n : ℕ) : Lp ℂ 2 μ :=
  (row_mem a hu F n).toLp _

def ConstantMean (F : ι → Lp ℂ ∞ μ) : Lp ℂ 2 μ :=
  (memLp_const (μ := μ) (p := 2) (∏ i, ∫ x, F i x ∂μ)).toLp _

def ClassLimit (F : ι → Lp ℂ ∞ μ) : Prop :=
  Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ range N, rowClass a hu F n)
    atTop (𝓝 (ConstantMean F))

theorem class_mean_ae (F : ι → Lp ℂ ∞ μ) (N : ℕ) :
    ∀ᵐ x ∂μ, ((N : ℂ)⁻¹ • ∑ n ∈ range N, rowClass a hu F n) x =
      (∑ n ∈ range N, ∏ i, F i ((U i ^ (a i (n+1))) x)) / (N : ℂ) := by
  have sum_ae (k : ℕ) : ∀ᵐ x ∂μ, (∑ n ∈ range k, rowClass a hu F n) x =
      ∑ n ∈ range k, ∏ i, F i ((U i ^ (a i (n+1))) x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ range k, rowClass a hu F n) (rowClass a hu F k),
        ih, (row_mem a hu F k).coeFn_toLp] with x hx hs hr
      rw [hx, Pi.add_apply,hs]
      exact congrArg (_ + ·) hr
  filter_upwards [Lp.coeFn_smul (N : ℂ)⁻¹ (∑ n ∈ range N, rowClass a hu F n),sum_ae N]
    with x hx hs
  rw [hx,Pi.smul_apply,hs,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem class_avg (F : ι → Lp ℂ ∞ μ) (N : ℕ) :
    (((N+1 : ℕ) : ℂ)⁻¹ • ∑ n ∈ range (N+1), rowClass a hu F n) =
      avg μ U (fun i => F i) (fun t => (Kuca.empirical (rows a) N t : ℂ)) := by
  have law := Kuca.empirical_law (rows a) N
  have d : Dom (Kuca.empirical (rows a) N) 1 (fun t => (Kuca.empirical (rows a) N t : ℂ)) :=
    ⟨law,zero_le_one,fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (law.1 t),one_mul]⟩
  apply Lp.ext
  filter_upwards [class_mean_ae a hu F (N+1),essential_rep d hu (fun i => essential_of_class (F i))]
    with x hx he
  rw [hx,he]
  exact (Kuca.empirical_mean (rows a) N (fun t => ∏ i, F i ((U i ^ t i) x))).symm

theorem class_iff (F : ι → Lp ℂ ∞ μ) {f : ι → X → ℂ} (h : ∀ i, f i =ᵐ[μ] F i) :
    ClassLimit a hu F ↔ NormLimit a μ U f := by
  have eq (i : ι) : (∫ x, f i x ∂μ) = ∫ x, F i x ∂μ := integral_congr_ae (h i)
  rw [norm_iff a,ClassLimit,← tendsto_add_atTop_iff_nat 1]
  simp_rw [class_avg,avg_congr_all_weights hu h,eq]
  unfold ConstantMean element
  rw [dif_pos (memLp_const _)]

theorem all_classes :
    (∀ F : ι → Lp ℂ ∞ μ, ClassLimit a hu F) ↔
    ∀ f : ι → X → ℂ, (∀ i, EssentialTest μ (f i)) → NormLimit a μ U f := by
  constructor
  · intro all f hf
    choose F eq using fun i => class_of_essential (hf i)
    exact (class_iff a hu F eq).mp (all F)
  · intro all F
    exact (class_iff a hu F (fun _ => EventuallyEq.rfl)).mpr
      (all _ (fun i => essential_of_class (F i)))

end Dynamics.JointRotation.Sequences
