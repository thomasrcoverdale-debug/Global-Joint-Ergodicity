import Dynamics.AdvanceFullWeights
import Dynamics.JEvents

/-! # Weak convergence for independent samples and closed null events

On a compact space the slices of a continuous function on the square
form a compact family. A finite approximation gives uniform convergence
of the inner averages. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Offset
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1900

variable {K A : Type} [TopologicalSpace K] [CompactSpace K] {π : A → K}

private theorem sample_le (π : A → K) {q : A → ℝ} (hp : prob q)
    (f g : C(K, ℝ)) : dist (sample π q f) (sample π q g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(∑' x, clip π q f x) - ∑' x, clip π q g x‖ ≤ _
  rw [← (clip_sum π hp f).tsum_sub (clip_sum π hp g)]
  have h x : ‖clip π q f x - clip π q g x‖ ≤ q x * ‖f - g‖ := by
    rw [clip, clip, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.1 x)]
    exact mul_le_mul_of_nonneg_left ((f - g).norm_coe_le_norm _) (hp.1 x)
  have sm := ((clip_sum π hp f).sub (clip_sum π hp g)).norm
  refine (norm_tsum_le_tsum_norm sm).trans ?_
  exact (sm.tsum_le_tsum h (hp.2.mul_right _).summable).trans_eq
    (by rw [(hp.2.mul_right _).tsum_eq, one_mul])

private def sliceSample (π : A → K) {q : A → ℝ} (hp : prob q) (f : C(K × K,ℝ)) :
    C(K,ℝ) :=
  ⟨fun x => sample π q (f.curry x),
    (LipschitzWith.continuous (show LipschitzWith 1 (sample π q) from
      LipschitzWith.of_dist_le_mul fun x y => by simpa using sample_le π hp x y)).comp
        f.curry.continuous⟩

private theorem twice_sample (π : A → K) {q : A → ℝ} (hp : prob q) (f : C(K × K,ℝ)) :
    sample (Prod.map π π) (twice q) f = sample π q (sliceSample π hp f) := by
  change (∑' p, clip (Prod.map π π) (twice q) f p) = _
  rw [(clip_sum (Prod.map π π) (double_prob hp) f).tsum_prod]
  refine tsum_congr fun x => ?_
  change (∑' y, (q x * q y) * f (π x,π y)) = q x * ∑' y, q y * f (π x,π y)
  simp_rw [mul_assoc,tsum_mul_left]

variable [MeasurableSpace K] [BorelSpace K] {ρ : ℕ → A → ℝ} {ν : Measure K}
  [IsProbabilityMeasure ν]

private theorem mean_le (ν : Measure K) [IsProbabilityMeasure ν] (f g : C(K,ℝ)) :
    dist (∫ x, f x ∂ν) (∫ x, g x ∂ν) ≤ dist f g := by
  have int (u : C(K, ℝ)) : Integrable u ν :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (int f) (int g), dist_eq_norm]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => f x - g x)
    (ae_of_all _ fun x => (f - g).norm_coe_le_norm x)

private def sliceMean (ν : Measure K) [IsProbabilityMeasure ν] (f : C(K × K,ℝ)) : C(K,ℝ) :=
  ⟨fun x => ∫ y, f.curry x y ∂ν,
    (LipschitzWith.continuous
      (show LipschitzWith 1 (fun u : C(K,ℝ) => ∫ y, u y ∂ν) from
        LipschitzWith.of_dist_le_mul fun x y => by simpa using mean_le ν x y)).comp
          f.curry.continuous⟩

private theorem slice_tendsto (hl : ∀ n, prob (ρ n)) (hf : Flat π ρ ν) (f : C(K × K,ℝ)) :
    Tendsto (fun n => sliceSample π (hl n) f) atTop (𝓝 (sliceMean ν f)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he4 : 0 < ε / 4 := by positivity
  obtain ⟨s,_,hs,cov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_range f.curry.continuous).totallyBounded _ he4
  have e : ∀ᶠ n in atTop, ∀ g ∈ s, dist (sample π (ρ n) g) (∫ y, g y ∂ν) < ε / 4 :=
    (eventually_all_finite hs).2 fun g _ => Metric.tendsto_nhds.mp (hf g) _ he4
  filter_upwards [e] with n hn
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ 3*(ε/4) by positivity)).mpr ?_)
    (by linarith)
  intro x
  obtain ⟨g,hg,close⟩ := Set.mem_iUnion₂.mp (cov ⟨x,rfl⟩)
  change dist (f.curry x) g < ε/4 at close
  change dist (sample π (ρ n) (f.curry x)) (∫ y, f.curry x y ∂ν) ≤ _
  have a := (sample_le π (hl n) (f.curry x) g).trans_lt close
  have b := (mean_le ν g (f.curry x)).trans_lt ((dist_comm _ _).trans_lt close)
  refine (dist_triangle _ (sample π (ρ n) g) _).trans ?_
  have t := dist_triangle (sample π (ρ n) g) (∫ y, g y ∂ν) (∫ y, f.curry x y ∂ν)
  linarith [hn g hg]

variable [SecondCountableTopology K]

theorem double_flat (hl : ∀ n, prob (ρ n)) (hf : Flat π ρ ν) :
    Flat (Prod.map π π) (fun n => twice (ρ n)) (ν.prod ν) := by
  intro f
  have i : Integrable f (ν.prod ν) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ i]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hf (sliceMean ν f)) _ (half_pos he),
    Metric.tendsto_nhds.mp (slice_tendsto hl hf f) _ (half_pos he)] with n a b
  rw [twice_sample π (hl n)]
  refine (dist_triangle _ (sample π (ρ n) (sliceMean ν f)) _).trans_lt ?_
  exact (add_lt_add ((sample_le π (hl n) _ _).trans_lt b) a).trans_eq (add_halves ε)

variable [T2Space K]

theorem flat_null (hl : ∀ n, prob (ρ n)) (hf : Flat π ρ ν) {S : Set A}
    (hn : ν (closure (π '' S)) = 0) :
    Tendsto (fun n => mass (ρ n) S) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨V,sub,hV,lt⟩ := (closure (π '' S)).exists_isOpen_lt_of_lt (μ := ν)
      (ENNReal.ofReal ε) (by rw [hn]; exact ENNReal.ofReal_pos.mpr he)
  have ltv : ν.real V < ε := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    ENNReal.ofReal_ne_top).mpr lt |>.trans_eq (ENNReal.toReal_ofReal he.le)
  obtain ⟨f,h0,h1,hb⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl
    isClosed_closure (Set.disjoint_left.mpr fun _ hnv hx => hnv (sub hx))
  have fi := f.continuous.integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have le : (∫ x, f x ∂ν) ≤ ν.real V := by
    have hVI := (integrable_const (μ := ν) (1 : ℝ)).indicator hV.measurableSet
    have hi : (∫ x, f x ∂ν) ≤ ∫ x, V.indicator (fun _ => (1:ℝ)) x ∂ν := by
      apply integral_mono fi hVI
      intro x
      by_cases hmem : x ∈ V
      · simpa [hmem] using (hb x).2
      · simp [hmem,show f x = 0 from h0 (Set.mem_compl hmem)]
    simpa [integral_indicator hV.measurableSet] using hi
  filter_upwards [(hf f).eventually (gt_mem_nhds (le.trans_lt ltv))] with n hn
  have major := event_majorant (hl n) S (fun a => f (π a)) (fun _ => hb _)
    (fun a ha => h1 (subset_closure ⟨a,ha,rfl⟩))
  have nn : 0 ≤ mass (ρ n) S := tsum_nonneg fun a => mul_nonneg ((hl n).1 a)
    (by by_cases ha : a ∈ S <;> simp [ha])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  refine lt_of_le_of_lt ?_ hn
  simpa only [expect,sample,← Complex.ofReal_mul,← Complex.ofReal_tsum,Complex.ofReal_re] using major

end Dynamics.JointRotation.Affine
