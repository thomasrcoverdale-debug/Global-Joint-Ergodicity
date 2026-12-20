import Dynamics.SixthLatticeDirect
import Dynamics.SixthLatticeProjected
import Dynamics.FifthKernelCode

/-! # A pure slot forces product on the selected first-copy support
The global paired pure test is replaced by the single-layout projected test.
The earlier mixed-moment theorem needs only the proper marginals. -/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {u : Ultrafilter ℕ}
  {s : Finset (Slots ι)} {f : Tests ι X} {j k : Slots ι}

variable [Fintype ι] {moving : Set ι}

/-- A test on the whole direct graph also tests every retained pure tensor. -/
theorem single_retained (hl : ∀ n, Law (ρ n)) (sub : s ⊆ Single.first ι)
    (pure : Single.Projected μ U ρ moving)
    (a : ∀ l ∈ s, Approx μ (useMap U l) (f l)) :
    Tendsto (sample μ U ρ s f) atTop (𝓝 (product μ s f)) := by
  let w : Tests ι X := fun j x => if j ∈ s then f j x else 1
  have aw (j) : Approx μ (useMap U j) (w j) := by
    by_cases h : j ∈ s
    · simpa [w,h] using a j h
    simpa [w,h] using (Poly.atom (Eigen.const μ (useMap U j) 1)).approx
  have hw (j) : BM (w j) := (aw j).1
  have ht := (Single.test_iff hl w hw).mp
    (pure _ (fun i => hw (.inl i)) (fun i _ => aw (.inl i)))
  have es : (Single.first ι).filter (· ∈ s) = s := by
    ext j
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hj => sub hj
  have e : sample μ U ρ (Single.first ι) w = sample μ U ρ s f := by
    funext n
    apply congrArg (expect (twice (ρ n)))
    funext p
    simp only [values,row,w,← prod_filter,es]
  have ep : product μ (Single.first ι) w = product μ s f := by
    have h j : (∫ x, w j x ∂μ) = if j ∈ s then (∫ x, f j x ∂μ) else 1 := by
      by_cases hj : j ∈ s <;> simp [w,hj]
    unfold product
    simp_rw [h,← prod_filter,es]
  rwa [e,ep] at ht

theorem Minimal.one_pure_single (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i l, Commute (U i) (U l)) (sub : s ⊆ Single.first ι)
    (pure : Single.Projected μ U ρ moving)
    (i : ι) (hj : j ∈ s)
    (hf : ∀ l, Measurable (f l)) (hb : ∀ l x, ‖f l x‖ ≤ 1)
    (ha : Approx μ (U i) (f j)) :
    moment μ U ρ u s f = product μ s f := by
  have aux (t : Finset (Slots ι)) (ht : t ⊆ s.erase j) :
      ∃ v : Tests ι X, (∀ l, Measurable (v l)) ∧ (∀ l x, ‖v l x‖ ≤ 1) ∧
      Approx μ (U i) (v j) ∧ (∀ l ∈ t, ∀ d, Approx μ (U d) (v l)) ∧
      moment μ U ρ u s f = moment μ U ρ u s v ∧ product μ s f = product μ s v := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f,hf,hb,ha,by simp,rfl,rfl⟩
    | @insert k t hk ih =>
      obtain ⟨ks,ts⟩ := insert_subset_iff.mp ht
      obtain ⟨v,mv,bv,aj,at',ev,pv⟩ := ih ts
      obtain ⟨e,p⟩ := hs.project_other hl he hi co i hj ks mv bv aj
      let g := project μ U (v k)
      refine ⟨update v k g,?_,?_,?_,?_,ev.trans e,pv.trans p⟩
      · intro l
        by_cases h : l = k
        · rw [h,update_self]; exact project_meas _ _ _
        rw [update_of_ne h]; exact mv l
      · intro l x
        by_cases h : l = k
        · rw [h,update_self]; exact project_bound _ _ _ _
        rw [update_of_ne h]; exact bv l x
      · rw [update_of_ne (mem_erase.mp ks).1.symm]; exact aj
      · intro l hl' d
        rcases mem_insert.mp hl' with rfl|hm
        · rw [update_self]; exact project_approx he hi co d _
        rw [update_of_ne (show l ≠ k by rintro rfl; exact hk hm)]
        exact at' _ hm _
  obtain ⟨v,mv,bv,_,at',ev,pv⟩ := aux (s.erase j) Subset.rfl
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (s.erase j).card by
    rw [card_erase_of_mem hj]
    have := hs.2.1
    omega)
  obtain ⟨kj,ks⟩ := mem_erase.mp hk
  obtain ⟨e,p⟩ := hs.project_other hl he hi co i ks (mem_erase.mpr ⟨kj.symm,hj⟩)
    mv bv (at' k hk i)
  rw [ev,pv,e,p]
  let w := update v j (project μ U (v j))
  have aw (l) (h : l ∈ s) : Approx μ (useMap U l) (w l) := by
    obtain ⟨d,ed⟩ : ∃ d, useMap U l = U d := by cases l <;> exact ⟨_,rfl⟩
    rw [ed]
    unfold w
    by_cases q : l = j
    · rw [q,update_self]; exact project_approx he hi co d _
    rw [update_of_ne q]
    exact at' l (mem_erase.mpr ⟨q,h⟩) d
  exact ((single_retained hl sub pure aw).mono_left hs.1).limUnder_eq

end Dynamics.JointRotation.Join
