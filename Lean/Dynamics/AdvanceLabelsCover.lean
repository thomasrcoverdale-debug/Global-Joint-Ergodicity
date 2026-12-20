import Dynamics.AdvanceMarkedLift
import Dynamics.AdvanceLabelsWitness
import Dynamics.AdvanceLabelsSample
import Dynamics.AdvanceLabelsLocal

-- Source module Dynamics.AdvanceMarkedTerms
section
/-! The finite choice from (U) at the start of §8. The tuple of terms
and the common intersection of profiles do not depend on the layout or N. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A I J K Y B : Type} [Fintype I] [MeasurableSpace Y] {η : Measure Y}
  [IsProbabilityMeasure η] {q : ℕ → A → ℝ}

theorem fixed_term_of_sum (hq : ∀ n, prob (q n)) (s : Finset J) (z : J → A → ℂ)
    (hb : ∀ j, ∃ C : ℝ, ∀ a, ‖z j a‖ ≤ C)
    (h : Joint.Strip.Positive (fun n => Joint.Strip.mean (q n) (fun a => ‖∑ j ∈ s, z j a‖))) :
    ∃ j ∈ s, Joint.Strip.Positive (fun n => Joint.Strip.mean (q n) (fun a => ‖z j a‖)) := by
  let p (j : J) (n : ℕ) := Joint.Strip.mean (q n) (fun a => ‖z j a‖)
  have hp (j : J) (n) : 0 ≤ p j n :=
    tsum_nonneg fun a => mul_nonneg ((hq n).1 a) (norm_nonneg _)
  have sum : Joint.Strip.Positive (fun n => ∑ j : s, p j.val n) := by
    refine h.mono fun n => ?_
    let w (j : J) (a : A) := q n a * ‖z j a‖
    have hw (j) (_ : j ∈ s) : Summable (w j) := by
      obtain ⟨C,hC⟩ := hb j
      exact Summable.of_nonneg_of_le (fun a => mul_nonneg ((hq n).1 a) (norm_nonneg _))
        (fun a => mul_le_mul_of_nonneg_left (hC a) ((hq n).1 a)) ((hq n).2.summable.mul_right C)
    rw [sum_coe_sort s (fun j => p j n)]
    change _ ≤ ∑ j ∈ s, ∑' a, w j a
    rw [← Summable.tsum_finsetSum hw]
    have hle (a : A) : q n a * ‖∑ j ∈ s, z j a‖ ≤ ∑ j ∈ s, w j a := by
      unfold w
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) ((hq n).1 a)
    exact (Summable.of_nonneg_of_le (fun a => mul_nonneg ((hq n).1 a) (norm_nonneg _))
      hle (summable_sum hw)).tsum_le_tsum hle (summable_sum hw)
  obtain ⟨j,hj⟩ := Joint.Strip.fixed_choice (fun j : s => p j.val) (fun _ => hp _) sum
  exact ⟨j,j.property,hj⟩

theorem fixed_product_term (hq : ∀ n, prob (q n)) {T : A → I → Y → Y}
    (hT : ∀ a i, MeasurePreserving (T a i) η η) (s : I → Finset J)
    (ψ : I → J → Y → ℂ) (hψ : ∀ i j, BM (ψ i j))
    (h : Joint.Strip.Positive (fun n => Joint.Strip.mean (q n)
      (fun a => ‖∫ y, ∏ i, ∑ j ∈ s i, ψ i j (T a i y) ∂η‖))) :
    ∃ w : I → J, (∀ i, w i ∈ s i) ∧ Joint.Strip.Positive (fun n => Joint.Strip.mean (q n)
      (fun a => ‖∫ y, ∏ i, ψ i (w i) (T a i y) ∂η‖)) := by
  let z (w : I → J) (a : A) := ∫ y, ∏ i, ψ i (w i) (T a i y) ∂η
  choose C hC hb using fun i j => (hψ i j).2
  have bd (w : I → J) (a : A) (y : Y) : ‖∏ i, ψ i (w i) (T a i y)‖ ≤ ∏ i, C i (w i) := by
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hb _ _ _
  have hint (a : A) (w : I → J) : Integrable (fun y => ∏ i, ψ i (w i) (T a i y)) η := by
    apply BM.int
    exact ⟨univ.measurable_prod fun i _ => (hψ i _).1.comp (hT _ i).measurable,
      _,prod_nonneg (fun i _ => hC i (w i)),bd w a⟩
  have eq (a : A) : (∫ y, ∏ i, ∑ j ∈ s i, ψ i j (T a i y) ∂η) =
      ∑ w ∈ Fintype.piFinset s, z w a := by
    simp_rw [prod_univ_sum s (fun i j => ψ i j (T a i _))]
    exact integral_finset_sum _ (fun w _ => hint a w)
  simp_rw [eq] at h
  have bounds (w) : ∃ C : ℝ, ∀ a, ‖z w a‖ ≤ C :=
    ⟨∏ i, C i (w i),fun a => by
      simpa [z] using norm_integral_le_of_norm_le_const (ae_of_all η (bd w a))⟩
  obtain ⟨w,hw,hw'⟩ := fixed_term_of_sum hq _ z bounds h
  exact ⟨w,Fintype.mem_piFinset.mp hw,hw'⟩

variable [MeasurableSpace K] [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
  [BorelSpace K] [CompactSpace K] [SecondCountableTopology K] {m : Measure K}
  [IsProbabilityMeasure m] {u : Ultrafilter ℕ} {g : A → ProbabilityMeasure (I → K)}
  {k : ProbabilityMeasure (I → K)} [MeasurableSpace B]

/-- Admissible approximations are finite sums of terms among profiles
containing the chosen global. A common positive intersection and a single
tuple of actual terms are obtained after selection. -/
theorem Occurs.common_terms (hk : Occurs q u g k) (hq : ∀ n, prob (q n))
    (hu : (u : Filter ℕ) ≤ atTop) (hS : Sides m k) (hg : ∀ a, Sides m (g a))
    {f : I → K → ℂ} (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0)
    {x : Y → K} (hx : Measurable x) {T : A → I → Y → Y}
    (hT : ∀ a i, MeasurePreserving (T a i) η η)
    (lift : ∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a : Measure (I → K)))
    {τ : Measure B} {P : J → Set B} {b : B} (hb : RobustProfiles τ P b)
    (ψ : I → J → Y → ℂ) (hψ : ∀ i j, BM (ψ i j))
    (hd : ∀ i, SlotApprox η (fun F => ∃ s : Finset J,
      (∀ j ∈ s, b ∈ P j) ∧ F = fun y => ∑ j ∈ s, ψ i j y) (f i ∘ x)) :
    ∃ (E : Finset J) (w : I → J), (∀ j ∈ E, b ∈ P j) ∧ 0 < τ {y | ∀ j ∈ E, y ∈ P j} ∧
      (∀ i, w i ∈ E) ∧ Joint.Strip.Positive (fun n => Joint.Strip.mean (q n)
        (fun a => ‖∫ y, ∏ i, ψ i (w i) (T a i y) ∂η‖)) := by
  obtain ⟨F,_,hF,hU⟩ := hk.extension_return hq hu hS hg hf hn hx hT lift
    (fun i F => ∃ s : Finset J, (∀ j ∈ s, b ∈ P j) ∧ F = fun y => ∑ j ∈ s, ψ i j y) hd
  choose s hs he using hF
  simp_rw [he] at hU
  obtain ⟨w,hw,hp⟩ := fixed_product_term hq hT s ψ hψ hU
  let E := univ.biUnion s
  have hE (j) (hj : j ∈ E) : b ∈ P j := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact hs i j hi
  exact ⟨E,w,hE,hb E hE,fun i => mem_biUnion.mpr ⟨i,mem_univ _,hw i⟩,hp⟩

end Dynamics.JointRotation.Join
end
end

-- Source module Dynamics.AdvanceMarkedScores
section
/-!
From (U) for a single tuple of terms to the numerical hypothesis in the
rotation witness. Uniform additive losses are permitted before selecting
the rotation data, so the finite cover may depend on the signal.
-/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A D Z : Type} [Fintype D] [MeasurableSpace Z] {ν : Measure Z}
  [IsProbabilityMeasure ν] {q : ℕ → A → ℝ}

private theorem score_bdd (p : D → Z → A → ℝ)
    (hp : ∀ d z a, p d z a ∈ Set.Icc (0:ℝ) 1) (a : A) :
    (∑ d, ∫ z, p d z a ∂ν) ∈ Set.Icc (0:ℝ) (Fintype.card D : ℝ) := by
  refine ⟨sum_nonneg (fun d _ => integral_nonneg fun z => (hp d z a).1),?_⟩
  have le (d : D) (_ : d ∈ univ) : (∫ z, p d z a ∂ν) ≤ (1:ℝ) := by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => p d z a)
      (C := (1:ℝ)) (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hp d z a).1]
        exact (hp d z a).2)
    exact (le_abs_self _).trans (by simpa using h)
  simpa using sum_le_sum le

/-- A deterministic layout-wise majorant carries through the countable
layout sum. The additive loss is paid just once because q is a law. -/
theorem score_estimate {r : A → ℝ} (hr : prob r) {H : A → ℂ}
    (p : D → Z → A → ℝ) (hp : ∀ d z a, p d z a ∈ Set.Icc (0:ℝ) 1)
    {ε C : ℝ} (le : ∀ a, ‖H a‖ ≤ ε + C * ∑ d, ∫ z, p d z a ∂ν) :
    Joint.Strip.mean r (fun a => ‖H a‖) ≤
      ε + C * Joint.Strip.mean r (fun a => ∑ d, ∫ z, p d z a ∂ν) := by
  let S (a : A) := ∑ d, ∫ z, p d z a ∂ν
  have hb a : S a ∈ Set.Icc (0:ℝ) (Fintype.card D : ℝ) := score_bdd p hp a
  have hs : Summable (fun a => r a * S a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hr.1 a) (hb a).1)
      (fun a => mul_le_mul_of_nonneg_left (hb a).2 (hr.1 a)) (hr.2.summable.mul_right _)
  have he := hr.2.mul_right ε
  have hle (a) : r a * ‖H a‖ ≤ r a * ε + C * (r a * S a) := by
    rw [mul_left_comm C,← mul_add]
    exact mul_le_mul_of_nonneg_left (le a) (hr.1 a)
  have hu := he.summable.add (hs.mul_left C)
  have h := (Summable.of_nonneg_of_le (fun a => mul_nonneg (hr.1 a) (norm_nonneg _)) hle hu)
    |>.tsum_le_tsum hle hu
  rw [he.summable.tsum_add (hs.mul_left C),he.tsum_eq,one_mul,tsum_mul_left] at h
  exact h

variable {ι : Type} {ρ : ℕ → Times ι → ℝ}

/-- A score cover requires no positive average. Instead it gives the
pointwise estimate for one fixed tensor, up to a prescribed small loss. -/
def ScoreCover (H : PairTimes ι → ℂ) (ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (Z D : Type) (_ : Fintype D) (_ : MeasurableSpace Z)
    (ν : Measure Z) (_ : IsProbabilityMeasure ν) (p : D → Z → PairTimes ι → ℝ),
    (∀ d z a, p d z a ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ d a, AEStronglyMeasurable (fun z => p d z a) ν) ∧
    (∀ d, ∀ᵐ z ∂ν, (∃ a, 0 < p d z a) →
      Joint.Strip.Labels.RotationData (readSlots e) {a | 0 < p d z a}) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ a, ‖H a‖ ≤ ε + C * ∑ d, ∫ z, p d z a ∂ν

theorem rotation_of_score_cover (hl : ∀ n, Law (ρ n)) {H : PairTimes ι → ℂ}
    (h : Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n)) (fun a => ‖H a‖)))
    (cover : ∀ ε > 0, ScoreCover H ε) : RotationWitness ρ := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨J,_,e,Z,D,_,_,ν,_,p,hp,hm,hr,C,hC,le⟩ := cover (δ/2) (half_pos hδ)
  refine ⟨J,inferInstance,e,Z,D,inferInstance,inferInstance,ν,inferInstance,p,hp,hm,hr,
    δ/2/C,div_pos (half_pos hδ) hC,he.mono fun n hn => ?_⟩
  have hb := hn.trans (score_estimate (double_prob (q := ρ n) (hl n)) p hp le)
  rw [div_le_iff₀ hC,mul_comm _ C]
  linarith

end Dynamics.JointRotation.Join
end
end

-- Source module Dynamics.AdvanceLabelsCover
section
/-! # A score cover from countably many local pieces

Uniform truncation uses only preservation of the one-slot laws.
The time grid and its reference shifts are chosen afterwards. Each
piece may have its own coordinates, corrections, and marked test.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

variable {ι J U A : Type} [Fintype ι] [Fintype J] [Fintype A]
    [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {H : PairTimes ι → ℂ} {ε C : ℝ}

/-- A finite collection of events, with no strip restriction on
their observed times, is enough for the estimate in ScoreCover. -/
theorem score_of_local_bound (e : J ↪ ι ⊕ ι) (D : A → Setting J U)
    (E : A → PairTimes ι → Set U)
    (geo : ∀ a, (D a).LocalGeometry μ) (mark : ∀ a, (D a).Analytic μ)
    (meas : ∀ a x, MeasurableSet (E a x))
    (ret : ∀ a x, ∀ᵐ u ∂μ, u ∈ E a x → (D a).Sample u (readSlots e x))
    (hC : 0 < C) (le : ∀ x, ‖H x‖ ≤ ε + C * ∑ a, μ.real (E a x)) :
    ScoreCover H ε := by
  choose B fin color good using fun a =>
    (D a).local_colors μ (readSlots e) (geo a) (mark a)
  letI : ∀ a, Fintype (B a) := fin
  let p : (Σ a, B a) → U → PairTimes ι → ℝ := fun k u x =>
    if color k.1 x = k.2 then (E k.1 x).indicator (fun _ => 1) u else 0
  refine ⟨J,inferInstance,e,U,Σ a, B a,inferInstance,inferInstance,μ,inferInstance,p,
    ?_,?_,?_,C,hC,?_⟩
  · rintro ⟨a,k⟩ u x
    by_cases hc : color a x = k
    · by_cases he : u ∈ E a x <;> simp [p,hc,he]
    · simp [p,hc]
  · rintro ⟨a,k⟩ x
    by_cases h : color a x = k
    · simp only [p,h,if_true]
      exact (measurable_const.indicator (meas a x)).aestronglyMeasurable
    · simp only [p,h,if_false]
      exact aestronglyMeasurable_const
  · rintro ⟨a,k⟩
    filter_upwards [good a,ae_all_iff.mpr (ret a)] with u hu hr active
    refine hu k _ active ?_
    intro x hx
    change 0 < p ⟨a,k⟩ u x at hx
    by_cases hc : color a x = k
    · refine ⟨hc,hr x ?_⟩
      by_contra hn
      simp [p,hn] at hx
    · simp [p,hc] at hx
  · intro x
    have identity (a : A) : (∑ k, ∫ u, p ⟨a,k⟩ u x ∂μ) = μ.real (E a x) := by
      rw [Finset.sum_eq_single (color a x)]
      · simp only [p,if_true]
        rw [integral_indicator (meas a x)]
        simp
      · intro k _ h
        simp [p,Ne.symm h]
      · simp
    rw [Fintype.sum_sigma]
    simp_rw [identity]
    exact le x

/-- The earlier hypothesis of shared corrections implies the pointwise
one. The extra return neighbourhood is not used in this proof. -/
theorem score_of_sample_bound (e : J ↪ ι ⊕ ι) (D : A → Setting J U)
    (E : A → PairTimes ι → Set U)
    (geo : ∀ a, (D a).Geometry μ) (mark : ∀ a, (D a).MarkedInput μ)
    (meas : ∀ a x, MeasurableSet (E a x))
    (ret : ∀ a x, ∀ᵐ u ∂μ, u ∈ E a x → (D a).Sample u (readSlots e x))
    (hC : 0 < C) (le : ∀ x, ‖H x‖ ≤ ε + C * ∑ a, μ.real (E a x)) :
    ScoreCover H ε := by
  exact score_of_local_bound e D E
    (fun a => (D a).local_of_geometry μ (geo a))
    (fun a => (D a).forget_rotation μ (mark a)) meas ret hC le

/-- The tail here is a union difference, so overlapping pieces are
permitted and their individual measures need not form a summable list. -/
private def tail (P : ℕ → Set U) (n : ℕ) : Set U :=
  (⋃ i, P i) \ (⋃ i : Fin n, P i.val)

private theorem tail_meas {P : ℕ → Set U} (m : ∀ i, MeasurableSet (P i)) (n : ℕ) :
    MeasurableSet (tail P n) := (MeasurableSet.iUnion m).diff
      (MeasurableSet.iUnion fun i : Fin n => m i.val)

private theorem tail_limit {P : ℕ → Set U} (m : ∀ i, MeasurableSet (P i)) :
    Tendsto (fun n => μ.real (tail P n)) atTop (𝓝 0) := by
  have anti : Antitone (tail P) := by
    intro n k h u hu
    refine ⟨hu.1,fun hn => hu.2 ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨i.val,i.isLt.trans_le h⟩,hi⟩
  have zero : (⋂ n, tail P n) = ∅ := by
    refine Set.eq_empty_of_forall_not_mem fun u hu => ?_
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hu 0).1
    exact (Set.mem_iInter.mp hu (i+1)).2 (Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hi⟩)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun n =>
    (tail_meas m n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [zero,measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim


/-- A countable choice of local patches in each slot. The candidate
sets need only cover the states in the actual event. Empty patches
may be repeated. The transforms used for truncation only need to
preserve the one-slot marginals. -/
def CountablePieces (H : PairTimes ι → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
    (E : PairTimes ι → Set U) (P : J → ℕ → Set U) (T : PairTimes ι → J → U → U)
    (D : (J → ℕ) → Setting J U) (C : ℝ),
    0 < C ∧ (∀ x, ‖H x‖ ≤ C * μ.real (E x)) ∧
    (∀ x, MeasurableSet (E x)) ∧ (∀ j i, MeasurableSet (P j i)) ∧
    (∀ x j, MeasurePreserving (T x j) μ μ) ∧
    (∀ x, ∀ᵐ u ∂μ, u ∈ E x → ∀ j, T x j u ∈ ⋃ i, P j i) ∧
    (∀ a, (D a).LocalGeometry μ) ∧ (∀ a, (D a).Analytic μ) ∧
    ∀ a x, ∀ᵐ u ∂μ, u ∈ E x → (∀ j, T x j u ∈ P j (a j)) →
      (D a).Sample u (readSlots e x)

/-- One finite truncation works for all layouts regardless of the
sampling measures. Its cost is bounded by the sum of the marginal tails. -/
theorem CountablePieces.score (h : CountablePieces H) {ε : ℝ} (hε : 0 < ε) : ScoreCover H ε := by
  obtain ⟨J,_,e,U,_,μ,_,E,P,T,D,C,hC,bound,mE,mP,mp,cov,geo,mark,sample⟩ := h
  have lim : Tendsto (fun n => ∑ j, μ.real (tail (P j) n)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => tail_limit (μ := μ) (mP j))
  obtain ⟨N,hN⟩ := (lim.eventually (gt_mem_nhds (div_pos hε hC))).exists
  let piece (a : J → Fin N) (x : PairTimes ι) :=
    E x ∩ (⋂ j, T x j ⁻¹' P j (a j).val)
  refine score_of_local_bound (μ := μ) e (fun a => D (fun j => (a j).val)) piece
    (fun _ => geo _) (fun _ => mark _) ?_ ?_ hC ?_
  · intro a x
    exact (mE x).inter (MeasurableSet.iInter fun j => (mp x j).measurable (mP j _))
  · intro a x
    filter_upwards [sample (fun j => (a j).val) x] with u hu hx
    exact hu hx.1 (Set.mem_iInter.mp hx.2)
  · intro x
    let miss (j : J) := T x j ⁻¹' tail (P j) N
    have sub : E x ≤ᵐ[μ] ((⋃ j, miss j) ∪ (⋃ a, piece a x) : Set U) := by
      filter_upwards [cov x] with u hu
      intro hux
      by_cases bad : u ∈ ⋃ j, miss j
      · exact Or.inl bad
      refine Or.inr ?_
      have choose_one (j : J) : ∃ i : Fin N, T x j u ∈ P j i.val := by
        refine Set.mem_iUnion.mp (show T x j u ∈ ⋃ i : Fin N, P j i.val from ?_)
        by_contra hm
        exact bad (Set.mem_iUnion.mpr ⟨j,hu hux j,hm⟩)
      choose a ha using choose_one
      exact Set.mem_iUnion.mpr ⟨a,hux,Set.mem_iInter.mpr ha⟩
    have loss : μ.real (E x) ≤ (∑ j, μ.real (tail (P j) N)) + ∑ a, μ.real (piece a x) := by
      have eq j : μ.real (miss j) = μ.real (tail (P j) N) :=
        (mp x j).measureReal_preimage (tail_meas (mP j) N).nullMeasurableSet
      refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans ?_
      refine (measureReal_union_le _ _).trans (add_le_add ?_ (measureReal_iUnion_fintype_le _))
      simpa only [eq] using measureReal_iUnion_fintype_le (μ := μ) miss
    apply (bound x).trans
    apply (mul_le_mul_of_nonneg_left loss hC.le).trans
    rw [mul_add]
    exact add_le_add_right ((lt_div_iff₀' hC).mp hN).le _

end Dynamics.JointRotation.Join
end
end
