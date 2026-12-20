import Dynamics.JSpecCenter

/-! Graph moments for actual doubled layouts, with arbitrary bounded measurable
tests. Uniform bounds permit countably supported laws throughout. -/

open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A ι X : Type} [Fintype ι]

abbrev Slots (ι : Type) := ι ⊕ ι
abbrev Tests (ι X : Type) := Slots ι → X → ℂ

theorem expect_const {q : A → ℝ} (h : prob q) (c : ℂ) : expect q (fun _ => c) = c := by
  unfold expect
  rw [tsum_mul_right,← Complex.ofReal_tsum,h.2.tsum_eq,Complex.ofReal_one,one_mul]

theorem expect_sub {q : A → ℝ} (h : prob q) {f g : A → ℂ}
    {B C : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖g x‖ ≤ C) :
    expect q (fun x => f x - g x) = expect q f - expect q g := by
  simp only [expect,mul_sub]
  exact (bounded_sum h hf).1.of_norm.tsum_sub (bounded_sum h hg).1.of_norm

theorem expect_mul {q : A → ℝ} {f : A → ℂ} (c : ℂ) :
    expect q (fun x => c * f x) = c * expect q f := by
  unfold expect
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

theorem norm_small {f : A → ℂ} {B C : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (c : ℂ)
    (hc : ‖c‖ ≤ C) (x : A) : ‖c * f x‖ ≤ C * B :=
  (norm_mul_le _ _).trans (mul_le_mul hc (hf _) (norm_nonneg _) ((norm_nonneg _).trans hc))

theorem lim_bounded (u : Ultrafilter ℕ) {v : ℕ → ℂ} {B : ℝ}
    (hb : ∀ n, ‖v n‖ ≤ B) :
    Tendsto v (u : Filter ℕ) (𝓝 (limUnder (u : Filter ℕ) v)) := by
  have h : Metric.closedBall (0:ℂ) B ∈ Ultrafilter.map v u := by
    exact Ultrafilter.mem_map.mpr (Eventually.of_forall (fun n => by
      simpa [Metric.mem_closedBall] using hb n))
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:ℂ) B).ultrafilter_le_nhds' _ h
  exact tendsto_nhds_limUnder ⟨y,hy⟩

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

def graph (U : ι → Equiv.Perm X) (p : PairTimes ι) (x : X) (j : Slots ι) :=
  (useMap U j ^ slot p j) x

def row (U : ι → Equiv.Perm X) (s : Finset (Slots ι)) (f : Tests ι X)
    (p : PairTimes ι) (x : X) := ∏ j ∈ s, f j (graph U p x j)

def values (μ : Measure X) (U : ι → Equiv.Perm X) (s : Finset (Slots ι))
    (f : Tests ι X) (p : PairTimes ι) := ∫ x, row U s f p x ∂μ

def sample (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (s : Finset (Slots ι)) (f : Tests ι X) (n : ℕ) :=
  expect (twice (ρ n)) (values μ U s f)

def product (μ : Measure X) (s : Finset (Slots ι)) (f : Tests ι X) :=
  ∏ j ∈ s, ∫ x, f j x ∂μ

def moment (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (f : Tests ι X) :=
  limUnder (u : Filter ℕ) (sample μ U ρ s f)

def Independent (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (l : Filter ℕ) (s : Finset (Slots ι)) :=
  ∀ f : Tests ι X, (∀ j, BM (f j)) → Tendsto (sample μ U ρ s f) l (𝓝 (product μ s f))

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem preserve (hu : ∀ i, Pres μ (U i)) (j : Slots ι) : Pres μ (useMap U j) := by
  cases j <;> exact hu _

omit [Fintype ι] [MeasurableSpace X] in
theorem row_bound (s : Finset (Slots ι)) {f : Tests ι X} {B : Slots ι → ℝ}
    (hb : ∀ j x, ‖f j x‖ ≤ B j) (p : PairTimes ι) (x : X) :
    ‖row U s f p x‖ ≤ ∏ j ∈ s, B j := by
  rw [row,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem row_bm (hu : ∀ i, Pres μ (U i)) (s : Finset (Slots ι)) {f : Tests ι X}
    (hf : ∀ j, BM (f j)) (p : PairTimes ι) : BM (row U s f p) := by
  choose B hB hb using fun j => (hf j).2
  refine ⟨?_,_,prod_nonneg (s:=s) (fun i _ => hB i),row_bound s hb p⟩
  exact s.measurable_prod fun j _ => (hf j).1.comp ((preserve hu j) (slot p j)).measurable

omit [Fintype ι] in
theorem val_bound (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Finset (Slots ι)) {f : Tests ι X} {B : Slots ι → ℝ}
    (hb : ∀ j x, ‖f j x‖ ≤ B j) (p : PairTimes ι) :
    ‖values μ U s f p‖ ≤ ∏ j ∈ s, B j := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all μ (row_bound (U := U) s hb p))

omit [Fintype ι] in
theorem sampled_limit (hl : ∀ n, Law (ρ n)) (u : Ultrafilter ℕ)
    (s : Finset (Slots ι)) {f : Tests ι X} (hf : ∀ j, BM (f j)) :
    Tendsto (sample μ U ρ s f) (u : Filter ℕ) (𝓝 (moment μ U ρ u s f)) := by
  choose B _ hb using fun j => (hf j).2
  exact lim_bounded u (B := ∏ j ∈ s, B j)
    (fun n => (bounded_sum (double_prob (q := ρ n) (hl n))
      (val_bound μ (U := U) s hb)).2)

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem row_invariant (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (s : Finset (Slots ι)) (f : Tests ι X) (p : PairTimes ι) (i : ι) (m : ℤ) :
    values μ U s (fun j x => f j ((U i ^ m) x)) p = values μ U s f p := by
  unfold values
  rw [← pres_integral_complex μ (hu i) m (row U s f p)]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only [row,graph]
  refine prod_congr rfl fun j _ => ?_
  have hc : Commute (U i) (useMap U j) := by cases j <;> exact co i _
  rw [← Equiv.Perm.mul_apply,(hc.zpow_zpow m (slot p j)).eq,Equiv.Perm.mul_apply]

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem moment_invariant (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (ρ : ℕ → Times ι → ℝ) (u : Ultrafilter ℕ)
    (s : Finset (Slots ι)) (f : Tests ι X) (i : ι) (m : ℤ) :
    moment μ U ρ u s (fun j x => f j ((U i ^ m) x)) = moment μ U ρ u s f := by
  unfold moment
  apply congrArg (limUnder (u : Filter ℕ))
  funext n
  apply congrArg (expect (twice (ρ n)))
  funext p
  exact row_invariant hu co s f p i m

end Dynamics.JointRotation.Join
