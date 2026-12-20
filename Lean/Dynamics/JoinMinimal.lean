import Dynamics.JoinDoubled

/-! Section 4.1. Minimize the failing marginal before selecting a single
free ultrafilter. Every proper marginal then converges along the whole
sequence and can be used against arbitrary earlier layouts. -/

open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem pair_independent (hl : ∀ n, Law (ρ n)) (hp : PairTests μ U ρ)
    (i j : Slots ι) (ne : i ≠ j) : Independent μ U ρ atTop {i,j} := by
  intro f hf
  let s : Finset (Slots ι) := {i,j}
  let c := product μ s f
  have eq : centeredPair μ U i j (f i) (f j) = fun p => values μ U s f p - c := by
    funext p
    simp [centeredPair,s,c,values,row,product,graph,ne]
  have h := hp i j ne _ _ (hf i) (hf j)
  rw [eq] at h
  choose B _ hb using fun k => (hf k).2
  have hh := h.add_const c
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  have hq := double_prob (q := ρ n) (hl n)
  rw [expect_sub hq (val_bound μ (U := U) s hb) (fun _ => le_rfl : ∀ _ : PairTimes ι, ‖c‖ ≤ ‖c‖),
    expect_const hq,sub_add_cancel]
  rfl

omit [IsProbabilityMeasure μ] in
theorem singleton_independent (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i)) (i : Slots ι) :
    Independent μ U ρ atTop {i} := by
  intro f _
  refine tendsto_const_nhds.congr fun n => ?_
  have eq (p : PairTimes ι) : values μ U {i} f p = product μ {i} f := by
    simp only [values,row,prod_singleton,graph,product]
    exact pres_integral_complex μ (preserve hu i) _ _
  rw [sample,funext eq,expect_const (double_prob (q := ρ n) (hl n))]

theorem small_independent (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : PairTests μ U ρ) {s : Finset (Slots ι)} (h : s.card < 3) :
    Independent μ U ρ atTop s := by
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h0|h1|h2
  · rw [card_eq_zero.mp h0]
    intro f _
    refine tendsto_const_nhds.congr fun n => ?_
    have e : values μ U ∅ f = fun _ => 1 := by funext p; simp [values,row]
    rw [sample,e,expect_const (double_prob (q := ρ n) (hl n))]
    simp [product]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    exact singleton_independent hl hu i
  · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp h2
    exact pair_independent hl hp i j ne

/-- The minimal nonproduct joining is expressed on all bounded measurable
tensor tests. Its filter of layouts and its support are independent of
the choice of any later test. -/
def Minimal (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (u : Ultrafilter ℕ) (s : Finset (Slots ι)) : Prop :=
  (u : Filter ℕ) ≤ atTop ∧ 3 ≤ s.card ∧
    (∀ t, t ⊂ s → Independent μ U ρ atTop t) ∧
    ∃ f, (∀ j, BM (f j)) ∧ moment μ U ρ u s f ≠ product μ s f

theorem minimal [Fintype ι] (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : PairTests μ U ρ) {f : ι → X → ℂ} (hf : ∀ i, BM (f i))
    (bad : ¬ Doubled μ U ρ f) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)), Minimal μ U ρ u s := by
  have fail : ¬ Independent μ U ρ atTop univ := fun h => bad (doubled_from_graph hl hu hf h)
  let F := univ.filter (fun t : Finset (Slots ι) => ¬ Independent μ U ρ atTop t)
  obtain ⟨s,hs,hmin⟩ := F.exists_min_image card ⟨univ,mem_filter.mpr ⟨mem_univ _,fail⟩⟩
  have fs := (mem_filter.mp hs).2
  have big : 3 ≤ s.card := le_of_not_gt (fun lt => fs (small_independent hl hu hp lt))
  have lower (t) (h : t ⊂ s) : Independent μ U ρ atTop t := by
    by_contra ht
    exact not_le.mpr (card_lt_card h) (hmin _ (mem_filter.mpr ⟨mem_univ _,ht⟩))
  unfold Independent at fs
  push_neg at fs
  obtain ⟨v,hv,hnot⟩ := fs
  rw [tendsto_iff_ultrafilter] at hnot
  push_neg at hnot
  obtain ⟨u,hu',hn⟩ := hnot
  refine ⟨u,s,hu',big,lower,v,hv,?_⟩
  intro he
  exact hn (he ▸ sampled_limit hl u s hv)

end Dynamics.JointRotation.Join
