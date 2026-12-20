import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Dynamics.JKernel
import Dynamics.JWeighted
import Dynamics.JoinMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Dynamics.JHaar
import Dynamics.JRotationBM
import Dynamics.AdvanceBridge
import Dynamics.AdvanceMarkedProjection
import Dynamics.AdvanceProjection

-- Source module Dynamics.AdvanceWeightCut
section
/-! Continuous offset weights for the completion argument in Theorem B.
Approximate the density itself just once in L¹. The two weights are then
linked pointwise, so that all continuous tests have the same error control. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Dynamics.JointRotation.Offset

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [T2Space K] {m : Measure K} [IsProbabilityMeasure m]
    {h : K → ℝ}

omit [TopologicalSpace K] [BorelSpace K] [CompactSpace K] [T2Space K] in
theorem tail (hi : Integrable h m) (hn : ∀ x, 0 ≤ h x) (hm : ∫ x, h x ∂m = 1) :
    Tendsto (fun j : ℕ => ∫ x, min (h x) (j : ℝ) ∂m) atTop (𝓝 1) := by
  rw [← hm]
  refine tendsto_integral_of_dominated_convergence (F := fun (j : ℕ) x => min (h x) (j : ℝ))
    h (fun j => (hi.inf (integrable_const (j : ℝ))).aestronglyMeasurable) hi
    (fun j => ae_of_all _ ?_) (ae_of_all _ ?_)
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn x) (Nat.cast_nonneg j))]
    exact min_le_left _ _
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (h x))]
      with j hj
    exact (min_eq_left hj).symm

omit [T2Space K] [IsProbabilityMeasure m] in
theorem test_integrable (hi : Integrable h m) (f : C(K, ℝ)) :
    Integrable (fun x => f x * h x) m :=
  hi.bdd_mul f.continuous.aestronglyMeasurable ⟨‖f‖, f.norm_coe_le_norm⟩

omit [TopologicalSpace K] [BorelSpace K] [CompactSpace K] [T2Space K] [IsProbabilityMeasure m] in
private theorem integral_error {u v e : K → ℝ} (hu : Integrable u m) (hv : Integrable v m)
    (he : Integrable e m) {c : ℝ} (hc : 0 ≤ c) {δ : ℝ}
    (hd : (∫ x, e x ∂m) ≤ δ) (hle : ∀ x, ‖u x - v x‖ ≤ c * e x) :
    ‖(∫ x, u x ∂m) - (∫ x, v x ∂m)‖ ≤ c * δ := by
  rw [← integral_sub hu hv]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hu.sub hv).norm (he.const_mul c) hle).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hd hc

private theorem clamp_diff (r s M : ℝ) : |min r M - min s M| ≤ |r - s| := by
  have h := abs_sub_le_iff.mp (le_refl |r - s|)
  rcases le_total r M with hr | hr <;> rcases le_total s M with hs | hs
  · rw [min_eq_left hr, min_eq_left hs]
  · rw [min_eq_left hr, min_eq_right hs, abs_sub_le_iff]; constructor <;> linarith
  · rw [min_eq_right hr, min_eq_left hs, abs_sub_le_iff]; constructor <;> linarith
  · rw [min_eq_right hr, min_eq_right hs, sub_self, abs_zero]; exact abs_nonneg _

/-- The retained density and the filling density converge together against all tests.
The first limit keeps track of the mass which is discarded by the cutoff. -/
theorem continuous_cut [m.WeaklyRegular] (hi : Integrable h m) (hn : ∀ x, 0 ≤ h x)
    {M : ℝ} (hM : 0 < M) :
    ∃ a b : ℕ → C(K, ℝ),
      (∀ j x, a j x ∈ Set.Ioc (0 : ℝ) 1) ∧ (∀ j x, b j x ∈ Set.Icc (0 : ℝ) M) ∧
      Tendsto (fun j => ∫ x, a j x * h x ∂m) atTop (𝓝 (∫ x, min (h x) M ∂m)) ∧
      ∀ f : C(K, ℝ), Tendsto (fun j =>
        (∫ x, (a j x * f x) * h x ∂m) + ∫ x, b j x * f x ∂m)
        atTop (𝓝 (M * ∫ x, f x ∂m)) := by
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hp (j : ℕ) : 0 < δ j := by unfold δ; positivity
  choose g eg ig using fun j => hi.exists_boundedContinuous_integral_sub_le (hp j)
  let d (j : ℕ) (x : K) := |g j x|
  have dc j : Continuous (d j) := (g j).continuous.abs
  have dn j x : 0 ≤ d j x := abs_nonneg _
  have ep j x : |h x - d j x| ≤ ‖h x - g j x‖ := by
    simpa only [d, Real.norm_eq_abs, abs_of_nonneg (hn x)]
      using abs_abs_sub_abs_le_abs_sub (h x) (g j x)
  have nz j x : 0 < max M (d j x) := lt_of_lt_of_le hM (le_max_left _ _)
  let a : ℕ → C(K, ℝ) := fun j =>
    ⟨fun x => M / max M (d j x),
      continuous_const.div (continuous_const.max (dc j)) (fun x => (nz j x).ne')⟩
  let b : ℕ → C(K, ℝ) := fun j =>
    ⟨fun x => M - min (d j x) M, continuous_const.sub ((dc j).min continuous_const)⟩
  have ha j x : a j x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hM (nz j x), (div_le_one (nz j x)).mpr (le_max_left _ _)⟩
  have hb j x : b j x ∈ Set.Icc (0 : ℝ) M :=
    ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self _ (le_min (dn j x) hM.le)⟩
  have iden j x : a j x * d j x = min (d j x) M := by
    change M / max M (d j x) * d j x = _
    rcases le_total (d j x) M with hl | hl
    · rw [max_eq_left hl, div_self hM.ne', one_mul, min_eq_left hl]
    · rw [max_eq_right hl, div_mul_cancel₀ _ (hM.trans_le hl).ne', min_eq_right hl]
  have approx j x : |a j x * h x - min (d j x) M| ≤ ‖h x - g j x‖ := by
    rw [← iden, ← mul_sub, abs_mul, abs_of_pos (ha j x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha j x).2).trans (ep j x)
  have lim (C : ℝ) : Tendsto (fun j => C * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim 2)
      (fun _ => norm_nonneg _) (fun j => ?_)
    refine integral_error (test_integrable hi (a j)) (hi.inf (integrable_const M))
      (hi.sub (ig j)).norm (by norm_num) (eg j) ?_
    intro x
    change ‖a j x * h x - min (h x) M‖ ≤ 2 * ‖h x - g j x‖
    rw [Real.norm_eq_abs]
    have h1 := abs_sub_le (a j x * h x) (min (d j x) M) (min (h x) M)
    have h2 := clamp_diff (h x) (d j x) M
    rw [abs_sub_comm (min (d j x) M)] at h1
    exact h1.trans (by linarith [approx j x, ep j x])
  · intro f
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim ‖f‖)
      (fun _ => norm_nonneg _) (fun j => ?_)
    have h1 : Integrable (fun x => (a j x * f x) * h x) m := test_integrable hi (a j * f)
    have h2 : Integrable (fun x => b j x * f x) m :=
      ((b j).continuous.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable f m := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_add h1 h2, ← integral_const_mul]
    refine integral_error (h1.add h2) (h3.const_mul M) (hi.sub (ig j)).norm
      (norm_nonneg _) (eg j) ?_
    intro x
    change ‖a j x * f x * h x + (M - min (d j x) M) * f x - M * f x‖ ≤
      ‖f‖ * ‖h x - g j x‖
    rw [show a j x * f x * h x + (M - min (d j x) M) * f x - M * f x =
      f x * (a j x * h x - min (d j x) M) by ring, norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm x) (by rw [Real.norm_eq_abs]; exact approx j x)
      (norm_nonneg _) (norm_nonneg _)

/-- Select indices going to infinity from any frequently occurring set, while
preserving all countably many iterated limits. -/
theorem diagonal {E : Type} [PseudoMetricSpace E]
    {u : ℕ → ℕ → ℕ → E} {v : ℕ → ℕ → E} {w : ℕ → E}
    (h1 : ∀ i j, Tendsto (u i j) atTop (𝓝 (v i j)))
    (h2 : ∀ i, Tendsto (v i) atTop (𝓝 (w i)))
    {P : ℕ → Prop} (bad : ∃ᶠ n in atTop, P n) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ (∀ j, P (s j)) ∧
      ∀ i, Tendsto (fun j => u i j (s j)) atTop (𝓝 (w i)) := by
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hp (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have ok j : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (j+1), dist (u i j n) (v i j) < δ j :=
    (eventually_all_finset _).mpr fun i _ => Metric.tendsto_nhds.mp (h1 i j) (δ j) (hp j)
  choose s hs using fun j => (bad.and_eventually ((eventually_ge_atTop j).and (ok j))).exists
  refine ⟨s, tendsto_atTop_mono (fun j => (hs j).2.1) tendsto_id,
    fun j => (hs j).1, ?_⟩
  intro i
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop i, hδ.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp (h2 i) _ (half_pos he)] with j hj hδj hv
  have hd := (hs j).2.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (dist_triangle _ (v i j) _).trans_lt
    ((add_lt_add (hd.trans hδj) hv).trans_eq (add_halves ε))

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightLaw
section
/-! Extract a sequence of completed probability laws from every putative bad
subsequence. The new laws have the prescribed reference offset limit against
every continuous test, not just against the tests used to select the indices. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Dynamics.JointRotation.Offset
variable {A K : Type} [TopologicalSpace K]

def sample (π : A → K) (p : A → ℝ) (f : C(K, ℝ)) : ℝ :=
  ∑' x, p x * f (π x)

def clip (π : A → K) (p : A → ℝ) (a : C(K, ℝ)) (x : A) : ℝ :=
  p x * a (π x)

def mix (π : A → K) (p u : A → ℝ) (a b : C(K, ℝ)) : A → ℝ :=
  clip π p a + clip π u b

variable {π : A → K} {p u : A → ℝ} {a b : C(K, ℝ)} [CompactSpace K]

theorem clip_sum (π : A → K) (hp : prob p) (a : C(K, ℝ)) : Summable (clip π p a) := by
  apply Summable.of_norm_bounded _ (hp.2.mul_right ‖a‖).summable
  intro x
  rw [clip, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.1 x)]
  exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (hp.1 x)

theorem mix_sum (π : A → K) (hp : prob p) (hu : prob u) (a b : C(K, ℝ)) :
    Summable (mix π p u a b) := (clip_sum π hp a).add (clip_sum π hu b)

private theorem mix_sample (π : A → K) (hp : prob p) (hu : prob u) (a b f : C(K, ℝ)) :
    sample π (mix π p u a b) f = sample π p (a*f) + sample π u (b*f) := by
  change _ = (∑' x, clip π p (a*f) x) + ∑' x, clip π u (b*f) x
  rw [← (clip_sum π hp (a*f)).tsum_add (clip_sum π hu (b*f))]
  apply tsum_congr
  intro x
  simp only [mix, Pi.add_apply, clip, ContinuousMap.mul_apply, add_mul, mul_assoc]

private theorem sample_dist (π : A → K) (hp : prob p) (f g : C(K, ℝ)) :
    dist (sample π p f) (sample π p g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(∑' x, clip π p f x) - ∑' x, clip π p g x‖ ≤ _
  rw [← (clip_sum π hp f).tsum_sub (clip_sum π hp g)]
  have h x : ‖clip π p f x - clip π p g x‖ ≤ p x * ‖f - g‖ := by
    rw [clip, clip, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp.1 x)]
    exact mul_le_mul_of_nonneg_left ((f - g).norm_coe_le_norm _) (hp.1 x)
  have sm := ((clip_sum π hp f).sub (clip_sum π hp g)).norm
  refine (norm_tsum_le_tsum_norm sm).trans ?_
  exact (sm.tsum_le_tsum h (hp.2.mul_right _).summable).trans_eq
    (by rw [(hp.2.mul_right _).tsum_eq, one_mul])

variable [MeasurableSpace K] {m : Measure K} {h : K → ℝ}
    {ρ υ : ℕ → A → ℝ}

/-- Weak convergence of the offsets to a probability measure. -/
def Flat (π : A → K) (ρ : ℕ → A → ℝ) (m : Measure K) : Prop :=
  ∀ f : C(K, ℝ), Tendsto (fun n => sample π (ρ n) f) atTop (𝓝 (∫ x, f x ∂m))

/-- Weak convergence of the offsets to a law with specified density. -/
def Density (π : A → K) (ρ : ℕ → A → ℝ) (m : Measure K) (h : K → ℝ) : Prop :=
  ∀ f : C(K, ℝ), Tendsto (fun n => sample π (ρ n) f) atTop (𝓝 (∫ x, f x * h x ∂m))

variable [IsProbabilityMeasure m] [BorelSpace K]

theorem flat_of_dense (hp : ∀ n, prob (ρ n)) {d : ℕ → C(K, ℝ)} (hd : DenseRange d)
    (hl : ∀ i, Tendsto (fun n => sample π (ρ n) (d i)) atTop (𝓝 (∫ x, d i x ∂m))) :
    Flat π ρ m := by
  intro f
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hd f _ he3
  have int (g : C(K, ℝ)) : Integrable g m :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : dist (∫ x, d i x ∂m) (∫ x, f x ∂m) ≤ dist f (d i) := by
    rw [dist_comm, dist_eq_norm, ← integral_sub (int f) (int (d i)), dist_eq_norm]
    simpa using norm_integral_le_of_norm_le_const (μ := m) (f := fun x => f x - d i x)
      (ae_of_all _ fun x => (f - d i).norm_coe_le_norm x)
  filter_upwards [Metric.tendsto_nhds.mp (hl i) _ he3] with n hn
  refine (dist_triangle _ (sample π (ρ n) (d i)) _).trans_lt ?_
  have hs := sample_dist π (hp n) f (d i)
  have ht := dist_triangle (sample π (ρ n) (d i)) (∫ x, d i x ∂m) (∫ x, f x ∂m)
  linarith

variable [T2Space K] [SecondCountableTopology K] [m.WeaklyRegular]

omit [SecondCountableTopology K] in
/-- Simultaneous selection of retained mass, total mass, and unnormalized tests. -/
theorem raw_extract (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (hd : Density π ρ m h) (hl : Flat π υ m) (hi : Integrable h m)
    (hn : ∀ x, 0 ≤ h x) {M : ℝ} (hM : 0 < M)
    {P : ℕ → Prop} (bad : ∃ᶠ n in atTop, P n) (d : ℕ → C(K, ℝ)) :
    ∃ (s : ℕ → ℕ) (a b : ℕ → C(K, ℝ)),
      Tendsto s atTop atTop ∧ (∀ j, P (s j)) ∧
      (∀ j x, a j x ∈ Set.Ioc (0 : ℝ) 1) ∧ (∀ j x, b j x ∈ Set.Icc (0 : ℝ) M) ∧
      Tendsto (fun j => ∑' x, clip π (ρ (s j)) (a j) x) atTop
        (𝓝 (∫ x, min (h x) M ∂m)) ∧
      Tendsto (fun j => ∑' x, mix π (ρ (s j)) (υ (s j)) (a j) (b j) x) atTop (𝓝 M) ∧
      ∀ i, Tendsto (fun j => sample π (mix π (ρ (s j)) (υ (s j)) (a j) (b j)) (d i))
        atTop (𝓝 (M * ∫ x, d i x ∂m)) := by
  obtain ⟨a, b, ha, hb, hret, hfill⟩ := continuous_cut hi hn hM
  let η j n := mix π (ρ n) (υ n) (a j) (b j)
  let L (f : C(K, ℝ)) (j : ℕ) := (∫ x, (a j x * f x) * h x ∂m) + ∫ x, b j x * f x ∂m
  have mixlim f j : Tendsto (fun n => sample π (η j n) f) atTop (𝓝 (L f j)) := by
    simp only [η, fun n => mix_sample π (hp n) (hu n) (a j) (b j) f]
    exact (hd (a j * f)).add (hl (b j * f))
  have masslim j : Tendsto (fun n => ∑' x, η j n x) atTop (𝓝 (L 1 j)) := by
    simpa only [sample, ContinuousMap.one_apply, mul_one] using mixlim 1 j
  have total : Tendsto (L 1) atTop (𝓝 M) := by
    simpa [L] using hfill 1
  let U (i j n : ℕ) := (sample π (ρ n) (a j), ∑' x, η j n x, sample π (η j n) (d i))
  let V (i j : ℕ) := ((∫ x, a j x * h x ∂m), L 1 j, L (d i) j)
  let W (i : ℕ) := ((∫ x, min (h x) M ∂m), M, M * ∫ x, d i x ∂m)
  have h1 i j : Tendsto (U i j) atTop (𝓝 (V i j)) :=
    (hd (a j)).prodMk_nhds ((masslim j).prodMk_nhds (mixlim (d i) j))
  have h2 i : Tendsto (V i) atTop (𝓝 (W i)) :=
    hret.prodMk_nhds (total.prodMk_nhds (hfill (d i)))
  obtain ⟨s, hs, hbad, hdiag⟩ := diagonal h1 h2 bad
  exact ⟨s, a, b, hs, hbad, ha, hb, (hdiag 0).fst_nhds,
    (hdiag 0).snd_nhds.fst_nhds, fun i => (hdiag i).snd_nhds.snd_nhds⟩

/-- Complete a bad subsequence to laws with flat offsets. The retained part
`v` is controlled by the old laws and by `c` times the new ones. A single
constant 2 suffices for eventual domination by the original pair of laws. -/
theorem complete (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (hd : Density π ρ m h) (hl : Flat π υ m) (hi : Integrable h m)
    (hn : ∀ x, 0 ≤ h x) {M : ℝ} (hm : 1 ≤ M)
    {P : ℕ → Prop} (bad : ∃ᶠ n in atTop, P n) :
    ∃ (s : ℕ → ℕ) (r v : ℕ → A → ℝ) (c : ℕ → ℝ),
      Tendsto s atTop atTop ∧ (∀ j, P (s j)) ∧
      (∀ j, prob (r j)) ∧ Flat π r m ∧
      (∀ᶠ j in atTop, ∀ x, r j x ≤ 2 * (ρ (s j) x + υ (s j) x)) ∧
      (∀ j, 0 < c j) ∧ Tendsto c atTop (𝓝 M) ∧
      (∀ j x, v j x ∈ Set.Icc (0 : ℝ) (ρ (s j) x)) ∧ (∀ j x, v j x ≤ c j * r j x) ∧
      Tendsto (fun j => ∑' x, v j x) atTop (𝓝 (∫ x, min (h x) M ∂m)) := by
  let d := TopologicalSpace.denseSeq C(K, ℝ)
  have hM := zero_lt_one.trans_le hm
  obtain ⟨s,a,b,hs,hbad,ha,hb,hret,ht,htest⟩ := raw_extract hp hu hd hl hi hn hM bad d
  let v j := clip π (ρ (s j)) (a j)
  let η j := mix π (ρ (s j)) (υ (s j)) (a j) (b j)
  let c j := ∑' x, η j x
  let r j x := η j x / c j
  have hv j x : v j x ∈ Set.Icc (0 : ℝ) (ρ (s j) x) :=
    ⟨mul_nonneg ((hp _).1 _) (ha j _).1.le, mul_le_of_le_one_right ((hp _).1 _) (ha j _).2⟩
  have hvη j x : v j x ≤ η j x :=
    le_add_of_nonneg_right (mul_nonneg ((hu _).1 _) (hb j _).1)
  have hη j x : 0 ≤ η j x := (hv j x).1.trans (hvη j x)
  have sm j : Summable (η j) := mix_sum π (hp _) (hu _) _ _
  have hc (j : ℕ) : 0 < c j := by
    have hx : ∃ x, 0 < ρ (s j) x := by
      by_contra! h0
      have zero : ρ (s j) = fun _ => (0 : ℝ) := funext fun x =>
        le_antisymm (h0 x) ((hp _).1 _)
      have hs1 := (hp (s j)).2.tsum_eq
      simp [zero] at hs1
    obtain ⟨x,hx⟩ := hx
    exact (sm j).tsum_pos (hη j) x ((mul_pos hx (ha j (π x)).1).trans_le (hvη j x))
  have hr j : prob (r j) := by
    refine ⟨fun x => div_nonneg (hη j x) (hc j).le, ?_⟩
    simp only [r, div_eq_mul_inv]
    simpa only [show (∑' x, η j x) = c j from rfl, mul_inv_cancel₀ (hc j).ne'] using
      (sm j).hasSum.mul_right (c j)⁻¹
  refine ⟨s, r, v, c, hs, hbad, hr, ?_, ?_, hc, ht, hv, ?_, hret⟩
  · apply flat_of_dense (d := d) hr (TopologicalSpace.denseRange_denseSeq C(K, ℝ))
    intro i
    have eq (j : ℕ) : sample π (r j) (d i) = sample π (η j) (d i) / c j := by
      simp only [sample, r, div_eq_mul_inv, ← tsum_mul_right]
      apply tsum_congr
      intro x
      ring
    simp_rw [eq]
    have hh := (htest i).div ht hM.ne'
    rwa [mul_div_cancel_left₀ _ hM.ne'] at hh
  · change Tendsto c atTop (𝓝 M) at ht
    filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hM))] with j hj x
    have hx := (hp (s j)).1 x
    have hy := (hu (s j)).1 x
    have le : η j x ≤ ρ (s j) x * M + υ (s j) x * M :=
      add_le_add (mul_le_mul_of_nonneg_left ((ha j (π x)).2.trans hm) hx)
        (mul_le_mul_of_nonneg_left (hb j (π x)).2 hy)
    apply (div_le_iff₀ (hc j)).mpr
    refine le.trans ?_
    rw [← add_mul, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hx hy)
  · intro j x
    rw [show c j * r j x = η j x by unfold r; rw [mul_div_cancel₀ _ (hc j).ne']]
    exact hvη j x

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeight
section
/-! # Completion of the marked-input energy estimate

Apply the completion on the doubled correlation kernel before taking the
fourth-root estimate. This avoids having to change the scalar weights.
The remaining dynamical input is energy decay for the flat-offset laws. -/
noncomputable section
open MeasureTheory Filter Topology Dynamics.Joint.Strip
namespace Dynamics.JointRotation.Offset

variable {A X : Type}

/-- A dominated part of mass t controls the doubled average up to 1 − t².
No independence assumption other than using the product sampling law occurs. -/
theorem doubled_bound {p r v : A → ℝ} (hp : prob p) (hr : prob r)
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ x, v x ∈ Set.Icc (0 : ℝ) (p x))
    (hle : ∀ x, v x ≤ c * r x) {k : A × A → ℝ} (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) :
    mean (twice p) k ≤ c ^ 2 * mean (twice r) k + (1 - (∑' x, v x) ^ 2) := by
  have vn x := (hv x).1
  have vs := Summable.of_nonneg_of_le vn (fun x => (hv x).2) hp.2.summable
  have vt : Summable (twice v) := vs.mul_of_nonneg vs vn vn
  have tv : (∑' z, twice v z) = (∑' x, v x) ^ 2 := by
    rw [vt.tsum_prod]
    simp only [twice, tsum_mul_left, tsum_mul_right, sq]
  have sp := (weighted (double_prob hp) hk).1
  have sr := (weighted (double_prob hr) hk).1
  have sm := (double_prob hp).2.summable
  have le : mean (twice p) k ≤
      ∑' z, (c ^ 2 * (twice r z * k z) + (twice p z - twice v z)) := by
    apply sp.tsum_le_tsum _ ((sr.mul_left _).add (sm.sub vt))
    intro z
    have vp : twice v z ≤ twice p z :=
      mul_le_mul (hv _).2 (hv _).2 (vn _) (hp.1 _)
    have vr : twice v z ≤ c ^ 2 * twice r z := by
      rw [twice, twice, sq, mul_mul_mul_comm c c]
      exact mul_le_mul (hle _) (hle _) (vn _) (mul_nonneg hc (hr.1 _))
    have t := mul_le_mul_of_nonneg_right vr (hk z).1
    have u := mul_le_of_le_one_right (sub_nonneg.mpr vp) (hk z).2
    rw [← mul_assoc]
    linarith only [t, u]
  rw [(sr.mul_left _).tsum_add (sm.sub vt), tsum_mul_left, sm.tsum_sub vt,
    (double_prob hp).2.tsum_eq, tv] at le
  exact le

variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {m : Measure K} [IsProbabilityMeasure m] [m.WeaklyRegular]
    {π : A → K} {ρ υ : ℕ → A → ℝ} {h : K → ℝ}
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : A → X → ℂ}

/-- Given any subsequence with an absolutely continuous offset limit, it
suffices to control completed laws with flat offsets and the displayed
uniform domination. No rate depending on the truncation height is needed. -/
theorem energy_of_density (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (hd : Density π ρ m h) (hl : Flat π υ m) (hi : Integrable h m)
    (hn : ∀ x, 0 ≤ h x) (hm : ∫ x, h x ∂m = 1) (hb : ∀ x y, ‖F x y‖ ≤ 1)
    (flat : ∀ (s : ℕ → ℕ) (r : ℕ → A → ℝ), Tendsto s atTop atTop →
      (∀ j, prob (r j)) → Flat π r m →
      (∀ᶠ j in atTop, ∀ x, r j x ≤ 2 * (ρ (s j) x + υ (s j) x)) →
      Tendsto (fun j => energy μ (r j) F) atTop (𝓝 0)) :
    Tendsto (fun n => energy μ (ρ n) F) atTop (𝓝 0) := by
  have hk z : ‖covariance μ F 0 z‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (corr_norm hb z).2⟩
  apply not_positive _ (fun n => (weighted (double_prob (hp n)) hk).2.1)
  rintro ⟨δ, hδ, bad⟩
  have tailLim : Tendsto (fun j : ℕ => 1 - (∫ x, min (h x) (j : ℝ) ∂m)^2)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tail hi hn hm).pow 2)
  obtain ⟨N, hN, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (tailLim.eventually (gt_mem_nhds hδ))).exists
  have hM : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨s, r, v, c, hs, hbad, hr, hflat, hdom, hc, hct, hv, hle, ht⟩ :=
    complete hp hu hd hl hi hn hM bad
  have lim := ((hct.pow 2).mul (flat s r hs hr hflat hdom)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2))
  simp only [mul_zero, zero_add] at lim
  have le := ge_of_tendsto' lim (fun j => (hbad j).trans
    (doubled_bound (hp (s j)) (hr j) (hc j).le (hv j) (hle j) hk))
  exact (not_lt_of_ge le) hsmall

/-- Every subsequence has a further sequence with an absolutely continuous
offset limit, expressed by a nonnegative integrable density. -/
def SubseqAC (π : A → K) (ρ : ℕ → A → ℝ) (m : Measure K) : Prop :=
  ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
    ∃ (t : ℕ → ℕ) (h : K → ℝ), Tendsto t atTop atTop ∧ Integrable h m ∧
      (∀ x, 0 ≤ h x) ∧ (∫ x, h x ∂m = 1) ∧ Density π (fun j => ρ (s (t j))) m h

/-- Uniform weighted decay for the original sampling laws. The only input
concerning correlations is the flat-offset energy estimate on dominated laws. -/
theorem weighted_of_flat_energy [Countable A] (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (hd : SubseqAC π ρ m) (hl : Flat π υ m)
    (hf : ∀ x, Measurable (F x)) (hb : ∀ x y, ‖F x y‖ ≤ 1)
    (flat : ∀ (s : ℕ → ℕ) (r : ℕ → A → ℝ), Tendsto s atTop atTop →
      (∀ j, prob (r j)) → Flat π r m →
      (∀ᶠ j in atTop, ∀ x, r j x ≤ 2 * (ρ (s j) x + υ (s j) x)) →
      Tendsto (fun j => energy μ (r j) F) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w : A → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      wError μ (ρ n) F w < ε := by
  apply uniform_weights hp hf hb _ ε hε
  have hk z : ‖covariance μ F 0 z‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (corr_norm hb z).2⟩
  apply not_positive _ (fun n => (weighted (double_prob (hp n)) hk).2.1)
  rintro ⟨δ,hδ,bad⟩
  choose s hs using fun j => (bad.and_eventually (eventually_ge_atTop j)).exists
  have sl : Tendsto s atTop atTop := tendsto_atTop_mono (fun j => (hs j).2) tendsto_id
  obtain ⟨t,h,tl,hi,hn,hm,hd'⟩ := hd s sl
  have suv : Flat π (fun j => υ (s (t j))) m := fun f => (hl f).comp (sl.comp tl)
  have lim := energy_of_density (μ := μ) (fun j => hp (s (t j))) (fun j => hu (s (t j)))
    hd' suv hi hn hm hb (fun k r hk => flat (fun j => s (t (k j))) r (sl.comp (tl.comp hk)))
  exact (not_lt_of_ge (ge_of_tendsto' lim (fun j => (hs (t j)).1))) hδ

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightAC
section
/-! # Absolute continuity of all weak offset limits

Use the compact-mixture construction and a countable dense family of continuous
tests to extract weak subsequences. Domination is passed to the limit by
extracting a simultaneous limit for the complementary positive law. -/
noncomputable section
open MeasureTheory Filter Topology
namespace Dynamics.JointRotation.Offset

variable {A K : Type} [TopologicalSpace K] [MeasurableSpace K]
    {π : A → K} {m ν : Measure K} {ρ υ r : ℕ → A → ℝ}

/-- Absolute continuity of every subsequential weak limit on one compact image.
Cofinal index maps suffice, as they have strictly increasing subsequences. -/
def AC (π : A → K) (ρ : ℕ → A → ℝ) (m : Measure K) : Prop :=
  ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ (ν : Measure K) [IsProbabilityMeasure ν],
    Flat π (fun n => ρ (s n)) ν → ν ≪ m

theorem Flat.refine (h : Flat π ρ ν) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Flat π (fun n => ρ (s n)) ν := fun f => (h f).comp hs

theorem AC.refine (h : AC π ρ m) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    AC π (fun n => ρ (s n)) m := fun _ ht => h _ (hs.comp ht)

variable [BorelSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [SecondCountableTopology K]

/-- Compactness in terms of the actual offset tests of the lattice laws. -/
theorem weak_extract (π : A → K) (hp : ∀ n, prob (ρ n)) :
    ∃ (t : ℕ → ℕ) (ν : Measure K), Tendsto t atTop atTop ∧
      IsProbabilityMeasure ν ∧ Flat π (fun j => ρ (t j)) ν := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,hν,lim⟩ := Join.compact_mixture (μ := Measure.dirac ())
    (g := fun a (_ : Unit) => π a) hp (fun _ => measurable_const) u
  have h (f : C(K, ℝ)) : Tendsto (fun j => sample π (ρ j) f)
      (u : Filter ℕ) (𝓝 (∫ x, f x ∂ν)) := by
    have hc := lim (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
    have eq (n : ℕ) : expect (ρ n) (fun p => (f (π p) : ℂ)) =
        (sample π (ρ n) f : ℂ) := by
      simp only [expect, sample, Complex.ofReal_tsum, Complex.ofReal_mul]
    simp [eq, integral_complex_ofReal] at hc
    simpa using (Complex.continuous_re.tendsto _).comp hc
  let d := TopologicalSpace.denseSeq C(K, ℝ)
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have good (j : ℕ) : ∀ᶠ n in (u : Filter ℕ), ∀ i ∈ Finset.range (j + 1),
      dist (sample π (ρ n) (d i)) (∫ x, d i x ∂ν) < δ j :=
    (eventually_all_finset _).mpr fun i _ => Metric.tendsto_nhds.mp (h (d i)) _
      (by unfold δ; positivity)
  choose t ht using fun j => ((good j).and ((eventually_ge_atTop j).filter_mono hu)).exists
  refine ⟨t, ν, tendsto_atTop_mono (fun j => (ht j).2) tendsto_id, hν,
    flat_of_dense (fun _ => hp _) (TopologicalSpace.denseRange_denseSeq C(K, ℝ)) ?_⟩
  intro i
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop i, hδ.eventually (gt_mem_nhds he)] with j hj hd
  exact ((ht j).1 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hd

/-- The weak-limit hypothesis supplies the integrable density used by completion. -/
theorem AC.subseq [IsProbabilityMeasure m] (ac : AC π ρ m) (hp : ∀ n, prob (ρ n)) :
    SubseqAC π ρ m := by
  intro s hs
  obtain ⟨t,ν,ht,hν,hl⟩ := weak_extract π (ρ := fun n => ρ (s n)) (fun _ => hp _)
  have hab := ac _ (hs.comp ht) ν hl
  refine ⟨t, fun x => (ν.rnDeriv m x).toReal, ht, Measure.integrable_toReal_rnDeriv,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa using Measure.integral_toReal_rnDeriv hab
  · intro f
    have eq : (∫ x, f x * (ν.rnDeriv m x).toReal ∂m) = ∫ x, f x ∂ν := by
      simpa only [smul_eq_mul, mul_comm] using integral_rnDeriv_smul (f := ⇑f) hab
    rw [eq]
    exact hl f

private theorem residual {p q a : A → ℝ} (hp : prob p) (hq : prob q) (ha : prob a)
    (hd : ∀ x, a x ≤ 2 * (p x + q x)) :
    prob (fun x => (1/3) * (2 * (p x + q x) - a x)) := by
  refine ⟨fun x => mul_nonneg (by norm_num) (sub_nonneg.mpr (hd x)), ?_⟩
  convert ((((hp.2.add hq.2).mul_left 2).sub ha.2).mul_left (1/3)) using 1
  norm_num

omit [MeasurableSpace K] [BorelSpace K] [TopologicalSpace.MetrizableSpace K] [SecondCountableTopology K] in
private theorem test_eq {p q a b : A → ℝ}
    (hp : prob p) (hq : prob q) (ha : prob a) (hb : prob b)
    (h : ∀ x, a x + (b x + b x + b x) = p x + q x + (p x + q x))
    (f : C(K, ℝ)) :
    sample π a f + (sample π b f + sample π b f + sample π b f) =
      sample π p f + sample π q f + (sample π p f + sample π q f) := by
  have sp := clip_sum π hp f
  have sq := clip_sum π hq f
  have sa := clip_sum π ha f
  have sb := clip_sum π hb f
  change (∑' x, clip π a f x) +
    ((∑' x, clip π b f x) + (∑' x, clip π b f x) + (∑' x, clip π b f x)) =
    (∑' x, clip π p f x) + (∑' x, clip π q f x) +
      ((∑' x, clip π p f x) + (∑' x, clip π q f x))
  rw [← sb.tsum_add sb, ← (sb.add sb).tsum_add sb, ← sa.tsum_add ((sb.add sb).add sb),
    ← sp.tsum_add sq, ← (sp.add sq).tsum_add (sp.add sq)]
  apply tsum_congr
  intro x
  simp only [clip, ← add_mul, h x]

omit [SecondCountableTopology K] in
private theorem four_limits {z : ℕ → A → ℝ} {P Q R Z : Measure K}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [IsProbabilityMeasure Z] (hp : ∀ n, prob (ρ n)) (hq : ∀ n, prob (υ n))
    (hr : ∀ n, prob (r n)) (hz : ∀ n, prob (z n))
    (lp : Flat π ρ P) (lq : Flat π υ Q) (lr : Flat π r R) (lz : Flat π z Z)
    (he : ∀ᶠ n in atTop, ∀ x, r n x + (z n x + z n x + z n x) =
      ρ n x + υ n x + (ρ n x + υ n x)) : R + (Z + Z + Z) = P + Q + (P + Q) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  let f : C(K, ℝ) := ⟨g, g.continuous⟩
  have hint (η : Measure K) [IsFiniteMeasure η] : Integrable g η :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (hint R) (hint (Z + Z + Z)),
      integral_add_measure (hint (Z + Z)) (hint Z), integral_add_measure (hint Z) (hint Z),
      integral_add_measure (hint (P + Q)) (hint (P + Q)), integral_add_measure (hint P) (hint Q)]
  have left := (lr f).add (((lz f).add (lz f)).add (lz f))
  have right := ((lp f).add (lq f)).add ((lp f).add (lq f))
  refine tendsto_nhds_unique (left.congr' ?_) right
  filter_upwards [he] with n hn
  exact test_eq (hp n) (hq n) (hr n) (hz n) hn f

private theorem dominated_limit (ac : AC π ρ m) (au : AC π υ m)
    (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n)) (hr : ∀ n, prob (r n))
    (hdom : ∀ᶠ n in atTop, ∀ x, r n x ≤ 2 * (ρ n x + υ n x))
    [IsProbabilityMeasure ν] (hl : Flat π r ν) : ν ≪ m := by
  classical
  let D n := ∀ x, r n x ≤ 2 * (ρ n x + υ n x)
  let z (n : ℕ) := if D n then fun x => (1/3) * (2 * (ρ n x + υ n x) - r n x)
    else r n
  have hz n : prob (z n) := by
    by_cases hd : D n
    · rw [show z n = _ from if_pos hd]
      exact residual (hp n) (hu n) (hr n) hd
    · rw [show z n = _ from if_neg hd]
      exact hr n
  have he : ∀ᶠ n in atTop, ∀ x, r n x + (z n x + z n x + z n x) =
      ρ n x + υ n x + (ρ n x + υ n x) := by
    filter_upwards [hdom] with n hn x
    rw [show z n = _ from if_pos (show D n from hn)]
    ring
  obtain ⟨s,P,hs,hP,lp⟩ := weak_extract π hp
  obtain ⟨t,Q,ht,hQ,lq⟩ := weak_extract π (ρ := fun j => υ (s j)) (fun j => hu _)
  obtain ⟨k,Z,hk,hZ,lz⟩ := weak_extract π (ρ := fun j => z (s (t j))) (fun j => hz _)
  have hac := ac s hs P lp
  have hau := au _ (hs.comp ht) Q lq
  have hh := hs.comp (ht.comp hk)
  have eq : ν + (Z + Z + Z) = P + Q + (P + Q) :=
    four_limits (fun j => hp (s (t (k j)))) (fun j => hu (s (t (k j))))
      (fun j => hr (s (t (k j)))) (fun j => hz (s (t (k j))))
      (lp.refine (ht.comp hk)) (lq.refine hk) (hl.refine hh) lz (hh.eventually he)
  intro S hS
  have h := congrArg (fun μ : Measure K => μ S) eq
  simp only [Measure.add_apply, hac hS, hau hS, add_zero, add_eq_zero] at h
  exact h.1

/-- The completed probability laws still satisfy absolute continuity on each
compact image, including images other than the offset used for completion. -/
theorem AC.dominated (ac : AC π ρ m) (au : AC π υ m)
    (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n)) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (hr : ∀ j, prob (r j))
    (hdom : ∀ᶠ j in atTop, ∀ x, r j x ≤ 2 * (ρ (s j) x + υ (s j) x)) : AC π r m := by
  intro t ht ν _ hl
  exact dominated_limit (ac.refine (hs.comp ht)) (au.refine (hs.comp ht))
    (fun _ => hp _) (fun _ => hu _) (fun _ => hr _) (ht.eventually hdom) hl

/-- A compact observation and a reference law. In the application this is a
homomorphism to its compact image with normalized Haar probability. -/
structure Test (A : Type) where
  space : Type
  [top : TopologicalSpace space]
  [met : TopologicalSpace.MetrizableSpace space]
  [compact : CompactSpace space]
  [second : SecondCountableTopology space]
  [meas : MeasurableSpace space]
  [borel : BorelSpace space]
  observe : A → space
  law : Measure space
  [probability : IsProbabilityMeasure law]

attribute [instance] Test.top Test.met Test.compact Test.second Test.meas Test.borel Test.probability

variable {I : Type*} {T : I → Test A}

/-- All required offset projections have absolutely continuous weak limits. -/
def AllAC (T : I → Test A) (ρ : ℕ → A → ℝ) : Prop :=
  ∀ i, AC (T i).observe ρ (T i).law

theorem AllAC.dominated (ac : AllAC T ρ) (au : AllAC T υ)
    (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n)) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (hr : ∀ j, prob (r j))
    (hdom : ∀ᶠ j in atTop, ∀ x, r j x ≤ 2 * (ρ (s j) x + υ (s j) x)) :
    AllAC T r := fun i => (ac i).dominated (au i) hp hu hs hr hdom

/-- The marked-input weighted estimate follows from its flat-offset energy
case. The latter is only required for laws satisfying all the same absolute
continuity tests. A flat reference sequence is sufficient. -/
theorem weighted_of_ac {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : A → X → ℂ} [Countable A]
    (hp : ∀ n, prob (ρ n)) (hu : ∀ n, prob (υ n))
    (ac : AllAC T ρ) (au : AllAC T υ) (i : I) (hl : Flat (T i).observe υ (T i).law)
    (hf : ∀ x, Measurable (F x)) (hb : ∀ x y, ‖F x y‖ ≤ 1)
    (flat : ∀ r : ℕ → A → ℝ, (∀ j, prob (r j)) → AllAC T r →
      Flat (T i).observe r (T i).law → Tendsto (fun j => energy μ (r j) F) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w : A → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      wError μ (ρ n) F w < ε :=
  weighted_of_flat_energy hp hu ((ac i).subseq hp) hl hf hb
    (fun _ r hs hr hflat hdom => flat r hr (ac.dominated au hp hu hs hr hdom) hflat) ε hε

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightBox
section
/-! # A single reference law for all compact rotation tests

Use the uniform law on the finite lattice box with sides {0,…,N}. Its Fourier
coefficients factor into geometric means. Therefore every dense compact
rotation with separating characters sees its Haar probability as the limit. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Offset

variable {ι : Type} [Fintype ι]

/-- The integer lattice point corresponding to a row of the finite box. -/
def point {N : ℕ} (t : ι → Fin (N+1)) : Times ι := fun i => ((t i).val : ℤ)

/-- Uniform box, with N + 1 terms on each axis. -/
def box (ι : Type) [Fintype ι] (N : ℕ) (x : Times ι) : ℝ :=
  ∑ t : ι → Fin (N+1), if x = point t then (Fintype.card (ι → Fin (N+1)) : ℝ)⁻¹ else 0

theorem box_law (ι : Type) [Fintype ι] (N : ℕ) : Law (box ι N) := by
  refine ⟨fun _ => sum_nonneg (fun _ _ => by split <;> positivity), ?_⟩
  have hc : (Fintype.card (ι → Fin (N+1)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := hasSum_sum (s := univ) (fun t : ι → Fin (N+1) => fun _ =>
    hasSum_ite_eq (point t) ((Fintype.card (ι → Fin (N+1)) : ℝ)⁻¹))
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc] at h
  exact h

private theorem box_test (N : ℕ) (g : Times ι → ℂ) :
    expect (box ι N) g =
      (Fintype.card (ι → Fin (N+1)) : ℂ)⁻¹ * ∑ t : ι → Fin (N+1), g (point t) := by
  let c := (Fintype.card (ι → Fin (N+1)) : ℝ)⁻¹
  let u (t : ι → Fin (N+1)) (x : Times ι) :=
    (((if x = point t then c else 0) : ℝ) : ℂ) * g x
  have h (t : ι → Fin (N+1)) : HasSum (u t) ((c : ℂ) * g (point t)) := by
    have ht := hasSum_single (f := u t) (point t) (by intro x hx; simp [u,hx])
    simpa [u] using ht
  have he := (hasSum_sum (s := univ) (fun t _ => h t)).tsum_eq
  simpa only [expect, box, c, u, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_sum, sum_mul] using he

private def geom (z : Circle) (N : ℕ) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ range N, (z : ℂ)^k

private theorem geom_limit (z : Circle) :
    Tendsto (geom z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases h : z = 1
  · rw [if_pos h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
    simp [geom, h, hn.ne']
  rw [if_neg h]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖(z:ℂ) - 1‖))
  intro N
  unfold geom
  rw [geom_sum_eq (mt Circle.coe_eq_one.mp h),norm_mul,norm_inv,Complex.norm_natCast,
    norm_div,mul_comm,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by simp; norm_num)

private theorem box_factor (N : ℕ) (θ : ι → Circle) :
    fourier (box ι N) θ = ∏ i, geom (θ i) (N+1) := by
  change expect (box ι N) (phase θ) = _
  rw [box_test]
  have one (i : ι) : geom (θ i) (N+1) =
      (((N+1 : ℕ) : ℂ)⁻¹ * ∑ t : Fin (N+1), (θ i : ℂ) ^ t.val) := by
    rw [geom, Fin.sum_univ_eq_sum_range]
  simp_rw [one]
  rw [prod_mul_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, inv_pow]
  simp only [phase,point,zpow_natCast]

/-- The same reference laws work at every nonzero frequency vector. -/
theorem box_cancel (ι : Type) [Fintype ι] : Cancels (box ι) := by
  intro θ hθ
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hθ
  have hz : (∏ j, if θ j = 1 then (1 : ℂ) else 0) = 0 :=
    prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [box_factor]
  rw [← hz]
  exact tendsto_finset_prod _ (fun j _ => (geom_limit (θ j)).comp (tendsto_add_atTop_nat 1))

/-- Describes the compact images tested by the weak-limit hypothesis. The
generator formula is the homomorphism from the free integral lattice. -/
def IsRotation (T : Test (Times ι)) : Prop :=
  ∃ (_ : CommGroup T.space) (_ : IsTopologicalGroup T.space)
    (_ : T.law.IsMulLeftInvariant), separates T.space ∧ DenseRange T.observe ∧
      ∃ a : ι → T.space, ∀ x, T.observe x = ∏ j, (a j) ^ (x j)

variable {ρ : ℕ → Times ι → ℝ}

/-- A single copy of a cancelling law has the correct offset limit on every
rotation test. Obtain this from the doubled result by using a trivial second walk. -/
theorem IsRotation.flat {T : Test (Times ι)} (ht : IsRotation T)
    (hp : ∀ n, Law (ρ n)) (hc : Cancels ρ) : Flat T.observe ρ T.law := by
  obtain ⟨grp,top,inv,sep,dense,a,ha⟩ := ht
  let b : ι → T.space := fun _ => 1
  have eq p : walk a b p = T.observe p.1 := by simp [walk, b, ha]
  have hd : DenseRange (walk a b) := by
    apply Dense.mono _ dense
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,0),eq _⟩
  intro f
  let g : C(T.space, ℂ) := ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩
  have hh := double_haar (μ := T.law) hp hc hd sep g
  have one (n : ℕ) : expect (ρ n) (fun _ => 1) = 1 := by
    simp only [expect,mul_one,← Complex.ofReal_tsum,(hp n).2.tsum_eq,Complex.ofReal_one]
  have obs (n : ℕ) :
      expect (twice (ρ n)) (fun p => g (walk a b p)) = (sample T.observe (ρ n) f : ℂ) := by
    have he := product_expect (q := ρ n) (hp n) (f := fun x => g (T.observe x))
      (g := fun _ => 1) (fun _ => g.norm_coe_le_norm _)
      (C := ‖g‖) (D := 1) (fun _ => by simp)
    simp only [one n, mul_one] at he
    simp only [eq]
    rw [he]
    simp only [expect, g, sample, Complex.ofReal_tsum, Complex.ofReal_mul,
      ContinuousMap.coe_mk]
  simp_rw [obs] at hh
  simp only [g, ContinuousMap.coe_mk, integral_complex_ofReal] at hh
  simpa using (Complex.continuous_re.tendsto _).comp hh

theorem Flat.ac {A K : Type} [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
    [MeasurableSpace K] [BorelSpace K] {m : Measure K} [IsProbabilityMeasure m]
    {π : A → K} {q : ℕ → A → ℝ} (h : Flat π q m) : AC π q m := by
  intro s hs ν _ hl
  have eq : ν = m := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    let f : C(K, ℝ) := ⟨g, g.continuous⟩
    exact tendsto_nhds_unique (hl f) (h.refine hs f)
  rw [eq]

variable {I : Type*} {T : I → Test (Times ι)}

theorem allAC_of_cancel (hp : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (rot : ∀ i, IsRotation (T i)) : AllAC T ρ :=
  fun i => ((rot i).flat hp hc).ac

/-- Transfer from flat-offset energy to the general uniform estimate.
Both the reference law and its simultaneous Haar limits are supplied here. -/
theorem weighted_of_rotations {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : Times ι → X → ℂ}
    (hp : ∀ n, Law (ρ n)) (ac : AllAC T ρ) (rot : ∀ i, IsRotation (T i)) (i : I)
    (hf : ∀ x, Measurable (F x)) (hb : ∀ x y, ‖F x y‖ ≤ 1)
    (flat : ∀ r : ℕ → Times ι → ℝ, (∀ j, Law (r j)) → AllAC T r →
      Flat (T i).observe r (T i).law → Tendsto (fun j => energy μ (r j) F) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      wError μ (ρ n) F w < ε :=
  weighted_of_ac (fun n => hp n) (fun n => box_law ι n) ac
    (allAC_of_cancel (box_law ι) (box_cancel ι) rot) i
    ((rot i).flat (box_law ι) (box_cancel ι)) hf hb flat ε hε

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightTorus
section
/-! # The complete family of countable torus tests

The target is the actual compact image of each homomorphism and the reference
law is its normalized Haar measure. This realizes the (AC) quantifiers without
assuming any auxiliary separation, density, or equidistribution instances. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Offset

abbrev TorusHom (ι : Type) := Multiplicative (Times ι) →* (ℕ → Circle)
variable {ι : Type}

def observeHom (ψ : TorusHom ι) :
    Multiplicative (Times ι) →* ψ.range.topologicalClosure :=
  ψ.codRestrict ψ.range.topologicalClosure (fun z => ψ.range.le_topologicalClosure ⟨z,rfl⟩)

theorem observeDense (ψ : TorusHom ι) :
    DenseRange (fun x : Times ι => observeHom ψ (Multiplicative.ofAdd x)) := by
  intro y
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  have eq : Set.range (Subtype.val ∘ fun x : Times ι => observeHom ψ (Multiplicative.ofAdd x)) =
      (ψ.range : Set (ℕ → Circle)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Multiplicative.ofAdd z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.toAdd, rfl⟩
  erw [eq]
  exact y.property

theorem observeSeparates (ψ : TorusHom ι) : separates ψ.range.topologicalClosure := by
  intro x y h
  obtain ⟨n,hn⟩ := Function.ne_iff.mp (show x.val ≠ y.val from mt Subtype.ext h)
  exact ⟨(Pi.evalMonoidHom (fun _ : ℕ => Circle) n).comp ψ.range.topologicalClosure.subtype,
    (continuous_apply n).comp continuous_subtype_val, hn⟩

variable [Fintype ι]
theorem generators (x : Times ι) :
    Multiplicative.ofAdd x =
      ∏ j, Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Times ι) ^ x j := by
  simp only [← ofAdd_zsmul, ← ofAdd_sum]
  apply congrArg Multiplicative.ofAdd
  funext i
  rw [sum_apply]
  simp only [← Pi.single_smul, zsmul_eq_mul, mul_one]
  exact (Fintype.sum_pi_single i x).symm

omit [Fintype ι] in
/-- The canonical test attached to a homomorphism into a countable product
of circles, viewed on the closure of its image. -/
def torusTest (ψ : TorusHom ι) : Test (Times ι) := by
  let K := ψ.range.topologicalClosure
  letI : CompactSpace K :=
    isCompact_iff_compactSpace.mp ψ.range.isClosed_topologicalClosure.isCompact
  letI : TopologicalSpace.MetrizableSpace K := IsEmbedding.subtypeVal.metrizableSpace
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let m : Measure K := Measure.haarMeasure C
  letI : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  exact Test.mk K (fun x => observeHom ψ (Multiplicative.ofAdd x)) m

theorem torusRotation (ψ : TorusHom ι) : IsRotation (torusTest ψ) := by
  let K := ψ.range.topologicalClosure
  refine ⟨inferInstanceAs (CommGroup K), inferInstanceAs (IsTopologicalGroup K),
    ?_, observeSeparates ψ, observeDense ψ,
    fun i => observeHom ψ (Multiplicative.ofAdd (Pi.single i (1 : ℤ))), ?_⟩
  · unfold torusTest
    dsimp only
    infer_instance
  · intro x
    change observeHom ψ (Multiplicative.ofAdd x) = _
    rw [generators x, map_prod]
    exact prod_congr rfl (fun _ _ => map_zpow _ _ _)

/-- Absolute continuity on every countable torus image, as in Theorem B. -/
def CountableAC (ρ : ℕ → Times ι → ℝ) : Prop := AllAC torusTest ρ

theorem countableAC_of_cancel {ρ : ℕ → Times ι → ℝ}
    (hp : ∀ n, Law (ρ n)) (hc : Cancels ρ) : CountableAC ρ :=
  allAC_of_cancel hp hc torusRotation

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceWeightTelescope
section
/-! # From a marked input estimate to uniform comparison of two tensors

Replace the entries one at a time, using the normalized difference in the
marked slot. The scalar weights are left unchanged in every replacement. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Dynamics.JointRotation.Offset
variable {ι X : Type} [Fintype ι]

def weightedMean (q : Times ι → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ)
    (w : Times ι → ℂ) (x : X) :=
  expect q (fun m => w m * tensor U f m x)

def weightedGap [MeasurableSpace X] (μ : Measure X) (q : Times ι → ℝ)
    (U : ι → Equiv.Perm X) (f g : ι → X → ℂ) (w : Times ι → ℂ) :=
  ∫ x, ‖weightedMean q U f w x - weightedMean q U g w x‖ ^ 2 ∂μ

variable {q : Times ι → ℝ} {U : ι → Equiv.Perm X} {w : Times ι → ℂ}
    {f g : ι → X → ℂ}

private theorem weighted_sum (hq : Law q) (U : ι → Equiv.Perm X) (x : X)
    (bf : ∀ i y, ‖f i y‖ ≤ 1) (hw : ∀ m, ‖w m‖ ≤ 1) :
    Summable (fun m => (q m : ℂ) * (w m * tensor U f m x)) ∧
    ‖weightedMean q U f w x‖ ≤ 1 := by
  have h := bounded_sum (q := q) hq (f := fun m => w m * tensor U f m x)
    (C := 1) (fun m => by
      rw [norm_mul]
      exact mul_le_one₀ (hw _) (norm_nonneg _) (tensor_bound bf _ _))
  exact ⟨h.1.of_norm, h.2⟩

private def blend (f g : ι → X → ℂ) (s : Finset ι) (j : ι) := if j ∈ s then f j else g j

private def markedInput (f g : ι → X → ℂ) (s : Finset ι) (i j : ι) : X → ℂ :=
  if j = i then fun x => (f i x - g i x) / 2 else blend f g s j

omit [Fintype ι] in
private theorem blend_bound (bf : ∀ i x, ‖f i x‖ ≤ 1) (bg : ∀ i x, ‖g i x‖ ≤ 1)
    (s : Finset ι) (j : ι) (x : X) : ‖blend f g s j x‖ ≤ 1 := by
  unfold blend
  split
  · exact bf _ _
  · exact bg _ _

omit [Fintype ι] in
private theorem marked_bound (bf : ∀ i x, ‖f i x‖ ≤ 1) (bg : ∀ i x, ‖g i x‖ ≤ 1)
    (s : Finset ι) (i j : ι) (x : X) : ‖markedInput f g s i j x‖ ≤ 1 := by
  unfold markedInput
  split
  · rw [norm_div]
    have h := (norm_sub_le (f i x) (g i x)).trans (add_le_add (bf i x) (bg i x))
    norm_num
    linarith
  · exact blend_bound bf bg _ _ _

private theorem tensor_step (U : ι → Equiv.Perm X) (f g : ι → X → ℂ)
    (s : Finset ι) (i : ι) (hi : i ∉ s) (m : Times ι) (x : X) :
    tensor U (blend f g (insert i s)) m x =
      tensor U (blend f g s) m x + 2 * tensor U (markedInput f g s i) m x := by
  let P (v : ι → X → ℂ) := ∏ j ∈ univ.erase i, v j ((U j ^ m j) x)
  have eq (v : ι → X → ℂ) : tensor U v m x = P v * v i ((U i ^ m i) x) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have e1 : P (blend f g (insert i s)) = P (blend f g s) := by
    apply prod_congr rfl
    intro j hj
    simp [blend,(mem_erase.mp hj).1]
  have e2 : P (markedInput f g s i) = P (blend f g s) := by
    apply prod_congr rfl
    intro j hj
    simp [markedInput,(mem_erase.mp hj).1]
  rw [eq, eq, eq, e1, e2]
  simp only [markedInput, blend, mem_insert_self, if_true, if_neg hi]
  ring

private theorem mean_step (hq : Law q) (U : ι → Equiv.Perm X)
    (bf : ∀ i x, ‖f i x‖ ≤ 1) (bg : ∀ i x, ‖g i x‖ ≤ 1) (hw : ∀ m, ‖w m‖ ≤ 1)
    (s : Finset ι) (i : ι) (hi : i ∉ s) (x : X) :
    weightedMean q U (blend f g (insert i s)) w x =
      weightedMean q U (blend f g s) w x + 2 * weightedMean q U (markedInput f g s i) w x := by
  have h1 := (weighted_sum hq U x (blend_bound bf bg s) hw).1
  have h2 := (weighted_sum hq U x (marked_bound bf bg s i) hw).1
  unfold weightedMean expect
  rw [← tsum_mul_left, ← h1.tsum_add (h2.mul_left 2)]
  apply tsum_congr
  intro m
  dsimp only
  rw [tensor_step U f g s i hi]
  ring

variable [MeasurableSpace X] {μ : Measure X}

theorem mean_bm (hq : Law q) (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i x, ‖f i x‖ ≤ 1) (hw : ∀ m, ‖w m‖ ≤ 1) :
    BM (weightedMean q U f w) := by
  refine ⟨?_, 1, zero_le_one, fun x => (weighted_sum hq U x bf hw).2⟩
  have hm m : Measurable (fun x => (q m : ℂ) * (w m * tensor U f m x)) :=
    measurable_const.mul (measurable_const.mul (univ.measurable_prod fun i _ =>
      (hf i).comp (hu i (m i)).measurable))
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Times ι)))
    (fun s => s.measurable_sum (fun m _ => hm m))
    (tendsto_pi_nhds.mpr fun x => (weighted_sum hq U x bf hw).1.hasSum)

variable [IsProbabilityMeasure μ] {ρ : ℕ → Times ι → ℝ}

private theorem bm_sq {a : X → ℂ} (ha : BM a) :
    Integrable (fun x => ‖a x‖ ^ 2) μ := by
  obtain ⟨hm,C,_,hb⟩ := ha
  apply (integrable_const (C^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2

private theorem gap_step {a b c d : X → ℂ} (hb : BM b) (hc : BM c) (hd : BM d)
    (he : ∀ x, a x = c x + 2 * d x) :
    (∫ x, ‖a x - b x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖c x - b x‖ ^ 2 ∂μ) + 8 * (∫ x, ‖d x‖ ^ 2 ∂μ) := by
  have hs : Integrable (fun x => ‖c x - b x‖ ^ 2) μ := bm_sq (hc.sub hb)
  have ht : Integrable (fun x => ‖d x‖ ^ 2) μ := bm_sq hd
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hs.const_mul 2) (ht.const_mul 8)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hs.const_mul 2).add (ht.const_mul 8))
  refine ae_of_all _ fun x => ?_
  have e : a x - b x = c x - b x + 2 * d x := by rw [he x]; ring
  simp only [Pi.add_apply]
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  nlinarith only [sq_nonneg (‖c x - b x‖ - 2 * ‖d x‖)]

/-- Uniformity for each fixed tuple with a marked normalized difference
implies uniform reduction from f to g with the supremum outside the norm. -/
theorem weighted_telescope (hp : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (bf : ∀ i x, ‖f i x‖ ≤ 1) (bg : ∀ i x, ‖g i x‖ ≤ 1)
    (marked : ∀ (v : ι → X → ℂ), (∀ j, Measurable (v j)) → (∀ j x, ‖v j x‖ ≤ 1) →
      ∀ i, v i = (fun x => (f i x - g i x) / 2) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
          wError μ (ρ n) (tensor U v) w < ε)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
      weightedGap μ (ρ n) U f g w < ε := by
  have meas (s : Finset ι) (i : ι) : Measurable (blend f g s i) := by
    unfold blend
    split
    · exact hf _
    · exact hg _
  have mm (s : Finset ι) (i j : ι) : Measurable (markedInput f g s i j) := by
    unfold markedInput
    split
    · exact ((hf i).sub (hg i)).div_const _
    · exact meas _ _
  have step (s : Finset ι) : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) → weightedGap μ (ρ n) U (blend f g s) g w < δ := by
    induction s using Finset.induction_on with
    | empty =>
      intro δ hδ
      have e : blend f g ∅ = g := by funext i; simp [blend]
      exact Eventually.of_forall fun _ _ _ => by simpa [e, weightedGap] using hδ
    | @insert i s hi ih =>
      intro δ hδ
      have hm := marked _ (mm s i) (marked_bound bf bg s i) i (by simp [markedInput])
      filter_upwards [ih (δ/4) (by positivity), hm (δ/16) (by positivity)] with n hn hm' w hw
      have le : weightedGap μ (ρ n) U (blend f g (insert i s)) g w ≤
          2 * weightedGap μ (ρ n) U (blend f g s) g w +
          8 * wError μ (ρ n) (tensor U (markedInput f g s i)) w :=
        gap_step (mean_bm (hp n) hu hg bg hw)
          (mean_bm (hp n) hu (meas s) (blend_bound bf bg s) hw)
          (mean_bm (hp n) hu (mm s i) (marked_bound bf bg s i) hw)
          (mean_step (hp n) U bf bg hw s i hi)
      linarith only [le, hn w hw, hm' w hw]
  have e : blend f g univ = f := by funext i; simp [blend]
  simpa only [e] using step univ ε hε

end Dynamics.JointRotation.Offset
end
end

-- Source module Dynamics.AdvanceCriterion
section
/-! The global endpoint. The unproved input is the construction of profiles
and state covers from an actual minimal obstruction. This input is a visible
argument of the last theorem, not a declaration in the global environment. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join
set_option synthInstance.maxSize 1024
variable {ι X : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}

namespace Join.Obstruction
variable (o : Obstruction μ U ρ)

def graphs := pointLaw o.hu o.hc

def test (y : Slots ι → Model U o.R) := ∏ j ∈ o.s, sensor j (y j)

theorem test_cont : Continuous o.test :=
  continuous_finset_prod _ fun j _ => (sensor_cont j).comp (continuous_apply j)

theorem test_nonzero : (∫ y, o.test y ∂o.ν) ≠ 0 := by
  unfold test
  rw [o.graph.tensors o.s sensor sensor_cont]
  exact o.signal

/-- A model is only needed at typical parameters with nonzero signal.
The extension is taken after forming the distribution of graph laws.
The countable family of profiles is chosen before the typical point. -/
def Realized : Prop :=
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → Model U o.R)) := borel _
  ∀ σ : Measure (ProbabilityMeasure (Slots ι → Model U o.R)), IsProbabilityMeasure σ →
    (∀ G : ProbabilityMeasure (Slots ι → Model U o.R) → ℂ, Continuous G →
      Tendsto (fun n => expect (twice (ρ n)) (fun p => G (o.graphs p))) (o.u : Filter ℕ)
        (𝓝 (∫ θ, G θ ∂σ))) →
    ∃ (B I : Type) (_ : MeasurableSpace B) (_ : Countable I)
      (τ : Measure B) (r : B → ProbabilityMeasure (Slots ι → Model U o.R))
      (P : I → Set B), MeasurePreserving r τ σ ∧
      ∀ᵐ b ∂τ, Occurs (fun n => twice (ρ n)) o.u o.graphs (r b) →
        (∫ y, o.test y ∂(r b : Measure (Slots ι → Model U o.R))) ≠ 0 →
        RobustProfiles τ P b → ProfileModel o.graphs (r b) τ P b

theorem witness (hl : ∀ n, Law (ρ n)) (h : o.Realized) : LocalWitness ρ := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → Model U o.R)) := borel _
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) :=
    isProbabilityMeasure_map o.hc.aemeasurable
  obtain ⟨σ,hσ,lim,select⟩ := o.nested.select_profiles o.test_cont o.test_nonzero
  obtain ⟨B,I,_,_,τ,r,P,pr,model⟩ := h σ hσ lim
  obtain ⟨b,hb,hocc,hne,hp⟩ := select τ r pr P _ model
  exact (hb hocc hne hp).witness hl o.minimal.1 hocc
    (m := μ.map (encode U o.hb)) hocc.marginal pointLaw.sides hp

end Join.Obstruction

/-- A counterexample under cancellation must produce an actual obstruction
for which the profile construction fails. -/
theorem failure_of_profiles (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j))
    {f : ι → X → ℂ} (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1)
    (bad : ¬ Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0)) : ∃ o : Obstruction μ U ρ, ¬ o.Realized := by
  obtain ⟨o⟩ := (initial_of_failure hl hc he hi co hf hb bad).obstruction hl he hi co
  exact ⟨o, fun h => excludes_transport hl hc (o.witness hl h)⟩

/-- CONDITIONAL general criterion. No transport witness or positivity on
actual sampled layouts occurs as an input. Constructing the profile model
for all minimal obstructions remains necessary. -/
theorem criterion_from_profiles (hl : ∀ n, Law (ρ n))
    (construct : Cancels ρ →
      ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
      (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
      ∀ o : Obstruction ν V ρ, o.Realized) :
    Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co f hf hb
  by_contra bad
  obtain ⟨o,ho⟩ := failure_of_profiles hl hc he hi co hf hb bad
  exact ho (construct hc ν V he hi co o)

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceWeightedCriterion
section
/-! From ordinary convergence to uniform reduction. The offset version needs
ordinary convergence only for laws flat on one chosen torus. -/
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Offset Join
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

/-- The first-moment, unweighted convergence needed for differencing. -/
def Ordinary (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) → Good μ ρ U f

def Reduction (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) →
    weightedGap μ (ρ n) U f (fun i => project μ U (f i)) w < ε

theorem ordinary_of_global (hl : ∀ n, Law (ρ n)) (h : Global ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : Ordinary μ U ρ := by
  intro g hg bg
  exact first_of_doubled hl he hi (fun i => ⟨hg i,1,zero_le_one,bg i⟩) bg
    ((doubled_iff hl he hi hg bg).mpr (h μ U he hi co g hg bg))

theorem weighted_of_ordinary (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (co : ∀ i j, Commute (U i) (U j)) (ord : Ordinary μ U ρ) : Reduction μ U ρ := by
  intro g hg bg ε hε
  refine weighted_telescope hl hu hg (fun i => project_meas μ U _) bg
    (fun i => project_bound μ U _) ?_ ε hε
  intro v hv bv i eq δ hδ
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hg i) (bg i)
  exact weighted_of_differences hl hu (hu i) (co i) hv bv
    (fun b => ord _ (fun j => (diff_bm (hu i) hv bv b j).1) (diff_bound _ bv b)) i ho δ hδ

theorem weighted_of_global (hl : ∀ n, Law (ρ n)) (h : Global ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : Reduction μ U ρ :=
  weighted_of_ordinary hl (fun i => Pres.of_ergodic (he i) (hi i)) co
    (ordinary_of_global hl h he hi co)

/-- One fixed torus can be chosen depending on the system. No hypothesis
on the Fourier coefficients of the original measures is used. -/
theorem weighted_of_flat (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ) (ψ : TorusHom ι)
    (hu : ∀ j, Pres μ (U j)) (co : ∀ i j, Commute (U i) (U j))
    (ord : ∀ r : ℕ → Times ι → ℝ, (∀ j, Law (r j)) → CountableAC r →
      Flat (torusTest ψ).observe r (torusTest ψ).law → Ordinary μ U r) :
    Reduction μ U ρ := by
  intro g hg bg ε hε
  refine weighted_telescope hl hu hg (fun i => project_meas μ U _) bg
    (fun i => project_bound μ U _) ?_ ε hε
  intro v hv bv i eq δ hδ
  have ho : OffKronecker μ (U i) (v i) := by rw [eq]; exact residual i (hg i) (bg i)
  have hm j : Measurable ⇑(U j) := by simpa using (hu j 1).measurable
  have hi j : Measurable ⇑(U j)⁻¹ := by simpa using (hu j (-1)).measurable
  refine weighted_of_rotations (F := tensor U v) hl ac torusRotation ψ
    (tensor_measurable hm hi hv) (tensor_bound bv) ?_ δ hδ
  intro r hr ar fr
  exact energy_limit hr hu (hu i) (co i) hv bv
    (fun b => ord r hr ar fr _ (fun j => (diff_bm (hu i) hv bv b j).1) (diff_bound _ bv b))
    i (ho.spectrum (hu i) ⟨hv i,1,zero_le_one,bv i⟩).dispersed

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceFullWeights
section
/-! The epsilon statement with the supremum outside the norm, arbitrary
bounded measurable inputs, complex measures on the lattice, and unmodified
conditional expectations. -/
open Filter MeasureTheory Topology Finset
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

def complexAverage (l : Times ι → ℂ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (x : X) :=
  ∑' m, l m * tensor U f m x

def UniformReduction (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
      Real.sqrt (∫ x, ‖complexAverage l U f x -
        complexAverage l U (fun i => μ[f i|eigenField μ U]) x‖ ^ 2 ∂μ) < ε

omit [MeasurableSpace X] [Fintype ι] in
theorem dominated_weight {l : Times ι → ℂ} {q : Times ι → ℝ} (h : ∀ x, ‖l x‖ ≤ q x) :
    ∃ w : Times ι → ℂ, (∀ x, ‖w x‖ ≤ 1) ∧ ∀ x, l x = (q x : ℂ) * w x := by
  refine ⟨fun x => l x / q x,fun x => ?_,fun x => ?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ((norm_nonneg _).trans (h x))]
    exact div_le_one_of_le₀ (h x) ((norm_nonneg _).trans (h x))
  · by_cases hz : q x = 0
    · have he := norm_le_zero_iff.mp ((h x).trans hz.le)
      simp [he]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)).symm

omit [IsProbabilityMeasure μ] in
private theorem scale_average (hu : ∀ i, Pres μ (U i))
    {q : Times ι → ℝ} {l w : Times ι → ℂ} (hl : ∀ x, l x = (q x : ℂ) * w x)
    {g : ι → X → ℂ} {c : ι → ℂ} (hf : ∀ i, f i =ᵐ[μ] c i • g i) :
    complexAverage l U f =ᵐ[μ] (∏ i, c i) • weightedMean q U g w := by
  have e (m : Times ι) (i : ι) : ∀ᵐ x ∂μ,
      f i ((U i ^ m i) x) = c i * g i ((U i ^ m i) x) :=
    (hu i (m i)).quasiMeasurePreserving.tendsto_ae.eventually (hf i)
  filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (e m))] with x hx
  simp only [complexAverage,Pi.smul_apply,smul_eq_mul,weightedMean,expect,← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [tensor,hx,prod_mul_distrib,hl]
  ring

omit [Fintype ι] in
theorem normalize_bm {g : X → ℂ} (hg : BM g) :
    ∃ (c : ℂ) (v : X → ℂ), c ≠ 0 ∧ Measurable v ∧ (∀ x, ‖v x‖ ≤ 1) ∧ g = c • v := by
  obtain ⟨hm,B,hn,hb⟩ := hg
  have hp : 0 < B+1 := by linarith
  refine ⟨Complex.ofReal (B+1),fun x => g x / Complex.ofReal (B+1),Complex.ofReal_ne_zero.mpr hp.ne',
    hm.div_const (Complex.ofReal (B+1)),fun x => ?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact div_le_one_of_le₀ ((hb x).trans (le_add_of_nonneg_right zero_le_one)) hp.le
  · funext x
    change g x = Complex.ofReal (B+1) * (g x / Complex.ofReal (B+1))
    exact (mul_div_cancel₀ (g x) (Complex.ofReal_ne_zero.mpr hp.ne')).symm

theorem Reduction.full (h : Reduction μ U ρ) (hu : ∀ i, Pres μ (U i)) :
    UniformReduction μ U ρ := by
  intro f hf ε hε
  choose c v hc hv bv eq using fun i => normalize_bm (hf i)
  have ep (i) : (μ[f i|eigenField μ U]) =ᵐ[μ] c i • project μ U (v i) := by
    rw [eq i]
    refine (condExp_smul (μ := μ) (c i) (v i) (eigenField μ U)).trans ?_
    filter_upwards [project_ae (μ := μ) U (hv i) (bv i)] with x hx
    simp only [Pi.smul_apply,hx]
  have hp : 0 < ‖∏ i, c i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (prod_ne_zero_iff.mpr (fun i _ => hc i)))
  filter_upwards [h v hv bv (ε^2 / ‖∏ i, c i‖^2) (div_pos (sq_pos_of_pos hε) hp)] with n hn l hl
  obtain ⟨w,hw,he⟩ := dominated_weight hl
  have a := scale_average hu he (fun i => EventuallyEq.of_eq (eq i))
  have b := scale_average hu he ep
  apply (Real.sqrt_lt' hε).mpr
  refine lt_of_eq_of_lt ?_ ((lt_div_iff₀' hp).mp (hn w hw))
  unfold weightedGap
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [a,b] with x hx hy
  simp only [hx,hy,Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,mul_pow]

theorem uniform_of_flat (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ) (ψ : TorusHom ι)
    (hu : ∀ j, Pres μ (U j)) (co : ∀ i j, Commute (U i) (U j))
    (ord : ∀ r : ℕ → Times ι → ℝ, (∀ j, Law (r j)) → CountableAC r →
      Flat (torusTest ψ).observe r (torusTest ψ).law → Ordinary μ U r) :
    UniformReduction μ U ρ :=
  (weighted_of_flat hl ac ψ hu co ord).full hu

theorem uniform_of_global (hl : ∀ n, Law (ρ n)) (h : Global ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : UniformReduction μ U ρ :=
  (weighted_of_global hl h he hi co).full (fun i => Pres.of_ergodic (he i) (hi i))

end Dynamics.JointRotation
end
end
