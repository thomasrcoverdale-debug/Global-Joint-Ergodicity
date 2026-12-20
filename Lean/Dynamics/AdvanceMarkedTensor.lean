import Dynamics.AdvanceMarkedGraph
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
Continuity of bounded measurable tensor tests on joinings with prescribed
marginals. Approximate one coordinate at a time to obtain estimates that
hold simultaneously for the limiting law and *all* sampled layouts.
-/

open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {I K : Type} [Fintype I] [MeasurableSpace K] {m : Measure K}
  [IsProbabilityMeasure m]

def Sides (m : Measure K) (ν : ProbabilityMeasure (I → K)) : Prop :=
  ∀ i, (ν : Measure (I → K)).map (fun y => y i) = m

def tensorValue (f : I → K → ℂ) (ν : ProbabilityMeasure (I → K)) : ℂ :=
  ∫ y, ∏ i, f i (y i) ∂(ν : Measure (I → K))

private theorem tensor_bm {f : I → K → ℂ} (hf : ∀ i, BM (f i)) :
    BM (fun y : I → K => ∏ i, f i (y i)) := by
  choose B hb hB using fun i => (hf i).2
  refine ⟨univ.measurable_prod fun i _ => (hf i).1.comp (measurable_pi_apply i),
    ∏ i, B i,prod_nonneg fun i _ => hb i,fun y => ?_⟩
  rw [norm_prod]
  exact prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hB i _)

omit [IsProbabilityMeasure m] in
/-- The constant in a one-slot substitution depends only on the other slots. -/
theorem Sides.err {ν : ProbabilityMeasure (I → K)} (h : Sides m ν) {f : I → K → ℂ}
    (hf : ∀ i, BM (f i)) {B : I → ℝ} (hB : ∀ j x, ‖f j x‖ ≤ B j)
    (i : I) {g : K → ℂ} (hg : BM g) :
    ‖tensorValue f ν - tensorValue (update f i g) ν‖ ≤
      (∏ j ∈ univ.erase i, B j) * ∫ x, ‖f i x - g x‖ ∂m := by
  let C := ∏ j ∈ univ.erase i, B j
  have hm : BM (fun y : I → K => f i (y i) - g (y i)) := by
    obtain ⟨ht,b,hb,hb'⟩ := (hf i).sub hg
    exact ⟨ht.comp (measurable_pi_apply i),b,hb,fun y => hb' (y i)⟩
  have eq : (∫ x, ‖f i x - g x‖ ∂m) =
      ∫ y, ‖f i (y i) - g (y i)‖ ∂(ν : Measure (I → K)) := by
    rw [← h i]
    exact integral_map (measurable_pi_apply i).aemeasurable
      ((hf i).1.sub hg.1).norm.aestronglyMeasurable
  unfold tensorValue
  rw [← integral_sub (tensor_bm hf).int (tensor_bm (bm_update hf i hg)).int,
    eq,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hm.int.norm.const_mul C) (ae_of_all _ fun y => ?_))
  dsimp only
  rw [factor_update f i g (fun j h => h (y j)),← prod_erase_mul univ _ (mem_univ i),
    ← mul_sub,norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hB j _)) (norm_nonneg _)

/-- Approximation by an arbitrary admissible class of sums in each slot. -/
def SlotApprox (m : Measure K) (Q : (K → ℂ) → Prop) (f : K → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ g, BM g ∧ Q g ∧ (∫ x, ‖f x - g x‖ ∂m) ≤ δ

private theorem tensor_approx_aux (m : Measure K) [IsProbabilityMeasure m]
    (Q : I → (K → ℂ) → Prop) (s : Finset I)
    (f : I → K → ℂ) (hf : ∀ i, BM (f i)) (hc : ∀ i ∉ s, Q i (f i))
    (hd : ∀ i ∈ s, SlotApprox m (Q i) (f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : I → K → ℂ, (∀ i, BM (g i)) ∧ (∀ i, Q i (g i)) ∧
      ∀ ν : ProbabilityMeasure (I → K), Sides m ν → ‖tensorValue f ν - tensorValue g ν‖ ≤ ε := by
  induction s using Finset.induction_on generalizing f ε with
  | empty =>
    exact ⟨f,hf,fun i => hc i (by simp),fun _ _ => by simpa using hε.le⟩
  | @insert i s hi ih =>
    choose B hb hB using fun j => (hf j).2
    let C := ∏ j ∈ univ.erase i, B j
    have hC : 0 ≤ C := prod_nonneg fun j _ => hb j
    have hp : 0 < (ε/2) / (C+1) := by positivity
    obtain ⟨v,hvm,hvQ,hv⟩ := hd i (mem_insert_self _ _) _ hp
    have ha : ∀ j ∉ s, Q j (update f i v j) := by
      intro j hj
      by_cases he : j = i
      · rw [he,update_self]
        exact hvQ
      rw [update_of_ne he]
      exact hc j (by simp [he,hj])
    have hd' : ∀ j ∈ s, SlotApprox m (Q j) (update f i v j) := by
      intro j hj
      have hne : j ≠ i := fun eq => hi (eq ▸ hj)
      rw [update_of_ne hne]
      exact hd j (mem_insert_of_mem hj)
    obtain ⟨g,hgm,hg,ha'⟩ := ih _ (bm_update hf i hvm) ha hd' (half_pos hε)
    refine ⟨g,hgm,hg,fun ν hν => ?_⟩
    have he := hν.err hf hB i hvm
    have he' : C * (∫ x, ‖f i x - v x‖ ∂m) ≤ ε / 2 := by
      have hl := (le_div_iff₀ (show 0 < C+1 by positivity)).mp hv
      have hl' : 0 ≤ ∫ x, ‖f i x - v x‖ ∂m := integral_nonneg fun _ => norm_nonneg _
      nlinarith
    refine (norm_sub_le_norm_sub_add_norm_sub _ (tensorValue (update f i v) ν) _).trans ?_
    exact (add_le_add (he.trans he') (ha' ν hν)).trans_eq (add_halves ε)


/-- The final sum in each slot is fixed before observing the joint law.
No common bound on the admissible approximating family is necessary. -/
theorem telescope (m : Measure K) [IsProbabilityMeasure m]
    (Q : I → (K → ℂ) → Prop) (f : I → K → ℂ) (hf : ∀ i, BM (f i))
    (hd : ∀ i, SlotApprox m (Q i) (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : I → K → ℂ, (∀ i, BM (g i)) ∧ (∀ i, Q i (g i)) ∧
      ∀ ν : ProbabilityMeasure (I → K), Sides m ν → ‖tensorValue f ν - tensorValue g ν‖ ≤ ε :=
  tensor_approx_aux m Q univ f hf (fun i hi => (hi (mem_univ i)).elim) (fun i _ => hd i) hε

variable [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K]

omit [TopologicalSpace.MetrizableSpace K] [CompactSpace K] [SecondCountableTopology K] in
private theorem bounded_bm (g : BoundedContinuousFunction K ℂ) : BM g :=
  ⟨g.continuous.measurable,‖g‖,norm_nonneg _,g.norm_coe_le_norm⟩

/-- Uniform continuity approximation is in the law variable, including
for discontinuous input observables. No approximant nor error constant
is allowed to depend on the coupling. -/
theorem tensor_approx (m : Measure K) [IsProbabilityMeasure m] (f : I → K → ℂ)
    (hf : ∀ i, BM (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ProbabilityMeasure (I → K) → ℂ, Continuous G ∧
      ∀ ν : ProbabilityMeasure (I → K), Sides m ν → ‖tensorValue f ν - G ν‖ ≤ ε := by
  have hd (i) : SlotApprox m Continuous (f i) := by
    intro δ hδ
    obtain ⟨v,hv,_⟩ := ((hf i).int (μ := m)).exists_boundedContinuous_integral_sub_le hδ
    exact ⟨v,bounded_bm v,v.continuous,hv⟩
  obtain ⟨g,_,hg,ha⟩ := telescope m (fun _ => Continuous) f hf hd hε
  exact ⟨tensorValue g,continuous_law_test (continuous_finset_prod _ fun j _ =>
    (hg j).comp (continuous_apply j)),ha⟩

/-- On the subspace of laws with fixed coordinate projections the weak
topology tests all bounded measurable tensors, even discontinuous ones. -/
theorem tensor_continuous_on (m : Measure K) [IsProbabilityMeasure m] {f : I → K → ℂ}
    (hf : ∀ i, BM (f i)) :
    ContinuousOn (tensorValue f) {ν | Sides m ν} := by
  intro ν hν
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨G,hG,ha⟩ := tensor_approx m f hf (show 0 < ε/4 by positivity)
  have he := (hG.continuousWithinAt (s := {ν | Sides m ν}) (x := ν)).tendsto
  filter_upwards [Metric.tendsto_nhds.mp he (ε/4) (by positivity),self_mem_nhdsWithin]
    with η hη hη'
  rw [dist_eq_norm] at hη ⊢
  have h := norm_sub_le_norm_sub_add_norm_sub (tensorValue f η) (G η) (tensorValue f ν)
  have h' := norm_sub_le_norm_sub_add_norm_sub (G η) (G ν) (tensorValue f ν)
  rw [norm_sub_rev (G ν)] at h'
  linarith [ha η hη',ha ν hν]

/-- A bounded measurable tensor chosen at a support point, followed by
a uniform perturbation on the actual layouts, still detects positive mass. -/
theorem Occurs.tensor_return {A : Type} {q : ℕ → A → ℝ} {u : Ultrafilter ℕ}
    {g : A → ProbabilityMeasure (I → K)} {k : ProbabilityMeasure (I → K)}
    (hk : Occurs q u g k) (hq : ∀ n, prob (q n)) (hS : Sides m k)
    (hg : ∀ a, Sides m (g a)) {f : I → K → ℂ} (hf : ∀ i, BM (f i))
    (hn : tensorValue f k ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in (u : Filter ℕ),
      ∀ H : A → ℂ, (∀ a, ‖H a - tensorValue f (g a)‖ ≤ ‖tensorValue f k‖ / 4) →
        c ≤ Joint.Strip.mass (q n) {a | ‖tensorValue f k‖ / 4 < ‖H a‖} := by
  let V := {x | ‖tensorValue f k‖ / 2 < ‖tensorValue f x‖}
  have hv : V ∈ 𝓝[{ν | Sides m ν}] k :=
    ((tensor_continuous_on m hf k hS).norm) (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hn)))
  obtain ⟨W,hw,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨c,hc,he⟩ := hk W hw
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n h H hH
  apply h.trans
  refine Joint.Strip.mass_mono (hq n) ?_ ?_
  · intro a
    by_cases ht : a ∈ g ⁻¹' W <;> simp [ht]
  · intro a ha
    by_cases ht : a ∈ g ⁻¹' W
    · have hv' : ‖tensorValue f k‖ / 2 < ‖tensorValue f (g a)‖ := hsub ⟨ht,hg a⟩
      change ‖tensorValue f k‖ / 4 < ‖H a‖
      have d := norm_sub_norm_le (tensorValue f (g a)) (H a)
      rw [norm_sub_rev] at d
      linarith [hH a]
    rw [Set.indicator_of_not_mem ht] at ha
    exact (lt_irrefl _ ha).elim

end Dynamics.JointRotation.Join
