import Dynamics.EightCartesianBasic
import Dynamics.EightDifferenceLaw
import Dynamics.JoinGraph

/-! # The variance on the Cartesian product
An independent pair of layouts gives a single layout of differences.
The product of ordinary autocorrelations is evaluated at that new layout. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Difference
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {q : Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

private theorem centered {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {g h : Y → ℂ} {c : ℂ} (mg : BM g) (mh : BM h)
    (eg : (∫ x, g x ∂ν) = c) (eh : (∫ x, h x ∂ν) = c) :
    (∫ x, (g x - c) * conj (h x - c) ∂ν) =
      (∫ x, g x * conj (h x) ∂ν) - c * conj c := by
  have p : Pres ν (1 : Equiv.Perm Y) := by
    intro n
    rw [one_zpow]
    exact MeasurePreserving.id ν
  have m : BM (fun x => conj (h x)) := by
    obtain ⟨mm,B,b,hb⟩ := mh
    exact ⟨Complex.continuous_conj.measurable.comp mm,B,b,fun x => by simpa using hb x⟩
  simpa only [corr2,centerFn,zpow_zero,Equiv.Perm.one_apply,integral_conj,
    starRingEnd_self_apply,map_sub,eg,eh] using corr_centered ν p p mg m 0 0

private def row (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (m : Times ι) (x : ι → X) :=
  ∏ i, f i ((U i ^ m i) (x i))

private theorem factored (g : ι → X → ℂ) :
    (∫ x, ∏ i, g i (x i) ∂spaceLaw ι μ) = ∏ i, ∫ y, g i y ∂μ :=
  @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => X)
    g (fun _ => ⟨μ⟩) (fun _ => show SigmaFinite μ from inferInstance)

private theorem mean (hu : ∀ i, Pres μ (U i)) (f : ι → X → ℂ) (m : Times ι) :
    (∫ x, row U f m x ∂spaceLaw ι μ) = ∏ i, ∫ y, f i y ∂μ := by
  refine (factored (μ := μ) (fun i x => f i ((U i ^ m i) x))).trans ?_
  exact prod_congr rfl fun i _ => pres_integral_complex μ (hu i) _ _

omit [IsProbabilityMeasure μ] in
private theorem move_pair {T : Equiv.Perm X} (ht : Pres μ T) (g : X → ℂ) (a b : ℤ) :
    (∫ x, g ((T^a) x) * conj (g ((T^b) x)) ∂μ) =
    ∫ x, g ((T^(a-b)) x) * conj (g x) ∂μ := by
  rw [← pres_integral_complex μ ht b (fun x => g ((T^(a-b)) x) * conj (g x))]
  simp only [← Equiv.Perm.mul_apply,← zpow_add,sub_add_cancel]

private def moments (μ : Measure X) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (m : Times ι) :=
  ∏ i, ∫ x, f i ((U i ^ m i) x) * conj (f i x) ∂μ

private theorem couple (hu : ∀ i, Pres μ (U i)) (f : ι → X → ℂ) (a b : Times ι) :
    (∫ x, row U f a x * conj (row U f b x) ∂spaceLaw ι μ) = moments μ U f (a-b) := by
  simp only [row,map_prod,← prod_mul_distrib]
  refine (factored (μ := μ) (fun i x => f i ((U i ^ a i) x) * conj (f i ((U i ^ b i) x)))).trans ?_
  exact prod_congr rfl fun i _ => move_pair (hu i) (f i) (a i) (b i)

theorem variance (hq : Law q) (hu : ∀ i, Pres μ (U i))
    (mf : ∀ i, Measurable (f i)) (bf : ∀ i x, ‖f i x‖ ≤ 1) :
    (∫ x, ‖expect q (fun t => ∏ i, f i ((U i ^ t i) (x i))) -
      (∏ i, ∫ y, f i y ∂μ)‖ ^ 2 ∂spaceLaw ι μ) =
    (expect (delta q) (fun t => ∏ i, ∫ y, f i ((U i ^ t i) y) * conj (f i y) ∂μ) -
      (∏ i, ∫ y, f i y ∂μ) * conj (∏ i, ∫ y, f i y ∂μ)).re := by
  let c := ∏ i, ∫ y, f i y ∂μ
  let ν := spaceLaw ι μ
  have mr (m) : Measurable (row U f m) :=
    univ.measurable_prod fun i _ =>
      (mf i).comp ((hu i (m i)).measurable.comp (measurable_pi_apply i))
  have br (m) (x) : ‖row U f m x‖ ≤ 1 := by
    rw [row,norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => bf i _)).trans (by simp)
  have r (m) : BM (row U f m) := ⟨mr m,1,zero_le_one,br m⟩
  have bound (m) : ‖moments μ U f m‖ ≤ 1 := by
    rw [← sub_zero m,← couple hu]
    have hb (x) : ‖row U f (m - 0) x * conj (row U f 0 x)‖ ≤ 1 := by
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (br _ _) (norm_nonneg _) (br _ _)
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all ν hb)
  have rep : covariance ν (row U f) c =
      fun p : PairTimes ι => moments μ U f (p.1-p.2) - c * conj c := by
    funext p
    exact (centered (ν := ν) (r _) (r _) (mean hu f p.1) (mean hu f p.2)).trans
      (congrArg (· - c * conj c) (couple hu f p.1 p.2))
  have id := square_identity (μ := ν) (F := row U f) hq mr br c
  rw [rep,Join.expect_sub (double_prob hq) (fun p => bound (p.1-p.2))
      (fun _ => (le_refl ‖c * conj c‖)), Join.expect_const (double_prob hq),
      ← expect_delta hq bound] at id
  exact (congrArg Complex.re id.symm)

end Dynamics.JointRotation.Cartesian
