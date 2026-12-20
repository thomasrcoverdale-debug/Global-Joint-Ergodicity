import Dynamics.JoinMinimal

/-! A nonproduct tensor can be marked in any retained slot. Removing
a replacement whose mixed moment is already product leaves the defect
unchanged. In particular, all retained inputs can be centered at once. -/

open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {i : Slots ι} {f : Tests ι X}

omit [MeasurableSpace X] in
theorem update_row (hi : i ∈ s) (f : Tests ι X) (g : X → ℂ) (p : PairTimes ι) (x : X) :
    row U s (update f i g) p x = g (graph U p x i) * row U (s.erase i) f p x := by
  unfold row
  rw [← mul_prod_erase s _ hi,update_self]
  apply congrArg (_ * ·)
  refine prod_congr rfl fun j hj => ?_
  rw [update_of_ne (mem_erase.mp hj).1]

omit [IsProbabilityMeasure μ] in
theorem update_product (hi : i ∈ s) (f : Tests ι X) (g : X → ℂ) :
    product μ s (update f i g) = (∫ x, g x ∂μ) * product μ (s.erase i) f := by
  unfold product
  rw [← mul_prod_erase s _ hi,update_self]
  apply congrArg (_ * ·)
  refine prod_congr rfl fun j hj => ?_
  rw [update_of_ne (mem_erase.mp hj).1]

theorem moment_sub (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j)) (hi : i ∈ s)
    (u : Ultrafilter ℕ) (hf : ∀ j, BM (f j)) {g : X → ℂ} (hg : BM g) :
    moment μ U ρ u s (update f i (f i - g)) =
      moment μ U ρ u s f - moment μ U ρ u s (update f i g) := by
  have hb := bm_update hf i hg
  have hd := bm_update hf i ((hf i).sub hg)
  have eq (p : PairTimes ι) :
      values μ U s (update f i (f i - g)) p =
        values μ U s f p - values μ U s (update f i g) p := by
    unfold values
    rw [← integral_sub (row_bm hu s hf p).int (row_bm hu s hb p).int]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    have hh := update_row (U := U) hi f (f i) p x
    rw [update_eq_self] at hh
    simp only [update_row hi, Pi.sub_apply,hh,sub_mul]
  choose B _ bB using fun j => (hf j).2
  choose C _ bC using fun j => (hb j).2
  refine tendsto_nhds_unique (sampled_limit hl u s hd)
    (((sampled_limit hl u s hf).sub (sampled_limit hl u s hb)).congr fun n => ?_)
  rw [sample,sample,sample,funext eq,expect_sub (double_prob (q := ρ n) (hl n))
    (val_bound μ s bB) (val_bound μ s bC)]

theorem Minimal.center_slot (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j)) (hi : i ∈ s)
    (hf : ∀ j, BM (f j)) :
    moment μ U ρ u s (update f i (centerFn μ (f i))) =
      moment μ U ρ u s f - product μ s f := by
  let c := ∫ x, f i x ∂μ
  have hc : BM (fun _ : X => c) :=
    ⟨measurable_const,‖c‖,norm_nonneg _,fun _ => le_rfl⟩
  have eq : sample μ U ρ s (update f i (fun _ => c)) =
      fun n => c * sample μ U ρ (s.erase i) f n := by
    funext n
    have ep : values μ U s (update f i (fun _ => c)) =
        fun p => c * values μ U (s.erase i) f p := by
      funext p
      simp only [values,update_row hi,integral_const_mul]
    rw [sample,ep,expect_mul,sample]
  have h := ((hs.2.2.1 _ (erase_ssubset hi) f hf).mono_left hs.1).const_mul c
  rw [← eq] at h
  have heq : c * product μ (s.erase i) f = product μ s f := by
    unfold c product
    exact mul_prod_erase s (fun j => ∫ x, f j x ∂μ) hi
  exact (moment_sub hl hu hi u hf hc).trans (congrArg (_ - ·) (h.limUnder_eq.trans heq))

theorem Minimal.centered (hs : Minimal μ U ρ u s)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j)) :
    ∃ f : Tests ι X, (∀ j, BM (f j)) ∧
      (∀ j ∈ s, (∫ x, f j x ∂μ) = 0) ∧ moment μ U ρ u s f ≠ 0 := by
  have aux (t : Finset (Slots ι)) (ht : t ⊆ s) :
      ∃ f : Tests ι X, (∀ j, BM (f j)) ∧ (∀ j ∈ t, (∫ x, f j x ∂μ) = 0) ∧
        moment μ U ρ u s f ≠ product μ s f := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨v,hv,ne⟩ := hs.2.2.2
      exact ⟨v,hv,by simp,ne⟩
    | @insert j t _ ih =>
      obtain ⟨hj,sub⟩ := insert_subset_iff.mp ht
      obtain ⟨v,hv,hz,ne⟩ := ih sub
      refine ⟨update v j (centerFn μ (v j)),bm_update hv j (center_bm μ (hv j)),?_,?_⟩
      · intro k hk
        by_cases e : k = j
        · rw [e,update_self,center_vanish μ (hv j)]
        · rw [update_of_ne e]
          exact hz k ((mem_insert.mp hk).resolve_left e)
      rw [hs.center_slot hl hu hj hv,update_product hj,center_vanish μ (hv j),zero_mul]
      exact sub_ne_zero.mpr ne
  obtain ⟨v,hv,hz,ne⟩ := aux s (Subset.refl s)
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hs.2.1)
  exact ⟨v,hv,hz,(prod_eq_zero hj (hz j hj) : product μ s v = 0) ▸ ne⟩

end Dynamics.JointRotation.Join
