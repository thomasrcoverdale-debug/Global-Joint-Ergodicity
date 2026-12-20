import Dynamics.SixthLatticePairing
import Dynamics.SixthLatticeMeas

/-! # A pinned anchor requires no extra projected tests -/
open MeasureTheory Filter Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Diagonal
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
set_option maxHeartbeats 1200000

theorem free_anchor (erg : ∀ i, Ergodic (U i) μ)
    (inv : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pure : Projected μ U ρ Set.univ)
    (a : ι) (pin : ∀ n t, ρ n t ≠ 0 → t a = 0) :
    Projected μ U ρ {i | i ≠ a} := by
  intro f hf mov
  obtain ⟨b,hb,pair⟩ := arbitrary_pair erg inv co a (hf a)
  have eq : (∫ x, b x ∂μ) = ∫ x, f a x ∂μ := by
    simpa using pair (fun _ => 1) ⟨measurable_const,1,zero_le_one,fun _ => by simp⟩
      aestronglyMeasurable_const
  let v := update f a b
  have hv (i) : Approx μ (U i) (v i) := by
    by_cases e : i = a
    · simpa [v,e] using hb
    · simpa [v,e] using mov i e
  have ht := pure v (fun i => (hv i).1) (fun i _ => hv i)
  have means : (∏ i, ∫ x, v i x ∂μ) = ∏ i, ∫ x, f i x ∂μ := by
    apply prod_congr rfl
    intro i _
    by_cases h : i = a
    · simpa [v,h] using eq
    simp [v,h]
  unfold Test at *
  rw [means] at ht
  refine ht.congr fun n => tsum_congr fun t => ?_
  by_cases z : ρ n t = 0
  · simp [z]
  apply congrArg ((ρ n t : ℂ) * ·)
  let g := fun i x => f i ((U i ^ t i) x)
  let S := (univ : Finset ι).erase a
  have hu i := Pres.of_ergodic (erg i) (inv i)
  have bm : BM (fun x => ∏ i ∈ S, g i x) := by
    choose C hC bC using fun i => (hf i).2
    exact ⟨S.measurable_prod fun i _ => (hf i).1.comp (hu i _).measurable,
      _,prod_nonneg (s := S) (fun i _ => hC i),fun x => by
        rw [norm_prod]
        exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => bC _ _⟩
  have mg : AEStronglyMeasurable[eigenField μ U] (fun x => ∏ i ∈ S, g i x) μ := by
    have aux (T : Finset ι) (h : T ⊆ S) :
        AEStronglyMeasurable[eigenField μ U] (fun x => ∏ i ∈ T, g i x) μ := by
      induction T using Finset.induction_on with
      | empty => simp only [prod_empty]; exact aestronglyMeasurable_const
      | @insert i s hi ih =>
        obtain ⟨hiS,hs⟩ := insert_subset_iff.mp h
        simp_rw [prod_insert hi]
        exact (pure_translated (U := U) (hu i) (mov i (mem_erase.mp hiS).1) (t i)).mul (ih hs)
    exact aux S (Subset.refl _)
  have ev (x) : (∏ i, v i ((U i ^ t i) x)) = b x * ∏ i ∈ S, g i x := by
    rw [← mul_prod_erase univ _ (mem_univ a),pin n t z,zpow_zero,Equiv.Perm.one_apply,
      show v a = b from update_self _ _ _]
    exact congrArg (b x * ·) (prod_congr rfl fun i hi => by
      rw [show v i = f i from update_of_ne (mem_erase.mp hi).1 _ _])
  have ef (x) : (∏ i, f i ((U i ^ t i) x)) = f a x * ∏ i ∈ S, g i x := by
    rw [← mul_prod_erase univ _ (mem_univ a),pin n t z,zpow_zero,Equiv.Perm.one_apply]
  unfold scalar
  simp_rw [ev,ef]
  exact pair _ bm mg

end Dynamics.JointRotation.Join.Single
