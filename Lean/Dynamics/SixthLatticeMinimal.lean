import Dynamics.SixthLatticeSingle

/-! # Restricting the minimal non-product marginal to the first copy -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem mem_first {j : Slots ι} (hj : j ∈ first ι) : ∃ i : ι, j = Sum.inl i := by
  obtain ⟨i,_,e⟩ := mem_map.mp hj
  exact ⟨i,e.symm⟩

theorem small (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : Pairs μ U ρ) {s : Finset (Slots ι)} (sub : s ⊆ first ι) (h : s.card < 3) :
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
    obtain ⟨a,rfl⟩ := mem_first (sub (mem_insert_self i _))
    obtain ⟨b,rfl⟩ := mem_first (sub (mem_insert_of_mem (mem_singleton_self j)))
    exact pair hl hp (fun e => ne (congrArg Sum.inl e))

theorem minimal (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : Pairs μ U ρ) {f : ι → X → ℂ} (hf : ∀ i, BM (f i))
    (bad : ¬ Test μ U ρ f) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)), s ⊆ first ι ∧ Minimal μ U ρ u s := by
  have bound : ∀ i, BM (Sum.elim f f i) := by intro i; cases i <;> exact hf _
  have fail : ¬ Independent μ U ρ atTop (first ι) := fun h =>
    bad ((test_iff hl _ bound).mpr (h _ bound))
  let F := (first ι).powerset.filter (fun t => ¬ Independent μ U ρ atTop t)
  obtain ⟨s,hs,hmin⟩ := F.exists_min_image card
    ⟨first ι,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fail⟩⟩
  have fs := (mem_filter.mp hs).2
  have sub := mem_powerset.mp (mem_filter.mp hs).1
  have big : 3 ≤ s.card := le_of_not_gt (fun lt => fs (small hl hu hp sub lt))
  have lower (t) (h : t ⊂ s) : Independent μ U ρ atTop t := by
    by_contra ht
    exact not_le.mpr (card_lt_card h) (hmin _
      (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans h.1 sub),ht⟩))
  unfold Independent at fs
  push_neg at fs
  obtain ⟨v,hv,hnot⟩ := fs
  rw [tendsto_iff_ultrafilter] at hnot
  push_neg at hnot
  obtain ⟨u,hu',hn⟩ := hnot
  refine ⟨u,s,sub,hu',big,lower,v,hv,?_⟩
  intro he
  exact hn (he ▸ sampled_limit hl u s hv)

/-- The moving slots are tested on the common pure point factor.
One may mark every slot moving, or allow a free anchor test. -/
def Projected (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (moving : Set ι) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) →
    (∀ i ∈ moving, Approx μ (U i) (f i)) → Test μ U ρ f

theorem marked (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (hp : Pairs μ U ρ) {moving : Set ι} (pure : Projected μ U ρ moving)
    {f : ι → X → ℂ} (hf : ∀ i, BM (f i)) (bad : ¬ Test μ U ρ f) :
    ∃ (u : Ultrafilter ℕ) (s : Finset (Slots ι)) (v : Tests ι X) (i : ι),
      s ⊆ first ι ∧ Minimal μ U ρ u s ∧ Sum.inl i ∈ s ∧ i ∈ moving ∧
      (∀ j, BM (v j)) ∧ (∀ j ∈ s, (∫ x, v j x ∂μ) = 0) ∧
      ¬ Approx μ (U i) (v (.inl i)) ∧ moment μ U ρ u s v ≠ 0 := by
  obtain ⟨u,s,sub,hs⟩ := minimal hl hu hp hf bad
  obtain ⟨v,hv,hz,hn⟩ := hs.centered hl hu
  have exists_bad : ∃ i, Sum.inl i ∈ s ∧ i ∈ moving ∧ ¬ Approx μ (U i) (v (.inl i)) := by
    by_contra! ha
    let w : Tests ι X := fun j x => if j ∈ s then v j x else 1
    have hw (j) : BM (w j) := by
      by_cases hj : j ∈ s
      · simpa [w,hj] using hv j
      simpa [w,hj] using (show BM (fun _ : X => (1:ℂ)) from
        ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩)
    have ap (j) (hj : j ∈ moving) : Approx μ (U j) (w (.inl j)) := by
      by_cases h : Sum.inl j ∈ s
      · simpa [w,h] using ha j h hj
      simpa [w,h] using (Poly.atom (Eigen.const μ (U j) 1)).approx
    have ht := (test_iff hl w hw).mp (pure _ (fun i => hw (.inl i)) ap)
    have es : (first ι).filter (· ∈ s) = s := by
      ext j
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun hj => sub hj
    have e : sample μ U ρ (first ι) w = sample μ U ρ s v := by
      funext n
      apply congrArg (expect (twice (ρ n)))
      funext p
      simp only [values,row,w,← prod_filter,es]
    have ep : product μ (first ι) w = product μ s v := by
      have h j : (∫ x, w j x ∂μ) = if j ∈ s then (∫ x, v j x ∂μ) else 1 := by
        by_cases hj : j ∈ s <;> simp [w,hj]
      unfold product
      simp_rw [h,← prod_filter,es]
    obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hs.2.1)
    rw [e,ep,show product μ s v = 0 from prod_eq_zero hj (hz _ hj)] at ht
    exact hn (ht.mono_left hs.1).limUnder_eq
  obtain ⟨i,hi,hm,ha⟩ := exists_bad
  exact ⟨u,s,v,i,sub,hs,hi,hm,hv,hz,ha,hn⟩

end Dynamics.JointRotation.Join.Single
