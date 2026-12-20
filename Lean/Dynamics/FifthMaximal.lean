import Dynamics.NextDistalStep
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A maximal tower modulo null sets

Enumerate a countable basis of the ambient real L² space. At each stage,
if a larger tower can meet the current open set, choose one that does.
The countable supremum is still a tower. Its L² subspace is closed,
so an extension adding a new L² vector would have missed a basis set.
-/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {m : MeasurableSpace Ω}

theorem Tower.exists_maximal_L2_with (μ : @Measure Ω m)
    [SeparableSpace (Lp ℝ 2 μ)] (T : ℕ → Ω → Ω) {B : MeasurableSpace Ω} (hb : B ≤ m)
    (P : MeasurableSpace Ω → Prop) (pB : P B)
    (lim : ∀ L : Filtration ℕ m, (∀ n, P (L n)) → P (⨆ n, L n)) :
    ∃ H, Tower μ T B H ∧ P H ∧ H ≤ m ∧ ∀ K, H ≤ K → Tower μ T B K → P K →
      ∀ f : Lp ℝ 2 μ, AEStronglyMeasurable[K] f μ → AEStronglyMeasurable[H] f μ := by
  haveI := UniformSpace.secondCountable_of_separable (Lp ℝ 2 μ)
  let A (H : MeasurableSpace Ω) := {f : Lp ℝ 2 μ | AEStronglyMeasurable[H] f μ}
  have inc {J K : MeasurableSpace Ω} (h : J ≤ K) : A J ⊆ A K := by
    rintro f ⟨g,mg,eg⟩
    exact ⟨g,mg.mono h,eg⟩
  obtain ⟨C,hC,_,basis⟩ := exists_countable_basis (Lp ℝ 2 μ)
  haveI : Countable C := hC.to_subtype
  haveI : Nonempty C := by
    obtain ⟨V,hV,_⟩ := basis.exists_subset_of_mem_open
      (Set.mem_univ (0 : Lp ℝ 2 μ)) isOpen_univ
    exact ⟨⟨V,hV⟩⟩
  obtain ⟨O,hO⟩ := exists_surjective_nat C
  let D := {J : MeasurableSpace Ω // Tower μ T B J ∧ P J}
  let hit (n : ℕ) (J : D) := ∃ f, f ∈ (O n).val ∧ f ∈ A J.val
  have next (n : ℕ) (J : D) : ∃ K : D, J.val ≤ K.val ∧
      (∀ P : D, J.val ≤ P.val → hit n P → hit n K) := by
    by_cases hh : ∃ P : D, J.val ≤ P.val ∧ hit n P
    · obtain ⟨P,hP,w⟩ := hh
      exact ⟨P,hP,fun _ _ _ => w⟩
    · exact ⟨J,le_rfl,fun P hP w => (hh ⟨P,hP,w⟩).elim⟩
  choose chooseNext grow takeHit using next
  let Z : ℕ → D := Nat.rec ⟨B,Tower.base,pB⟩ chooseNext
  let L : Filtration ℕ m :=
    ⟨fun n => (Z n).val,monotone_nat_of_le_succ (fun n => grow n (Z n)),
      fun n => ((Z n).property.1.bounds hb).2⟩
  let H := ⨆ n, L n
  have ht : Tower μ T B H := Tower.limit L (fun n => (Z n).property.1)
  have hH : H ≤ m := (ht.bounds hb).2
  refine ⟨H,ht,lim L (fun n => (Z n).property.2),hH,?_⟩
  intro K hK tK pK f hf
  change f ∈ A H
  by_contra bad
  have closed : IsClosed (A H) := isClosed_aestronglyMeasurable hH
  obtain ⟨V,hV,hfV,sub⟩ := basis.exists_subset_of_mem_open
    (show f ∈ (A H)ᶜ from bad) closed.isOpen_compl
  obtain ⟨n,hn⟩ := hO ⟨V,hV⟩
  have eq : (O n).val = V := congrArg Subtype.val hn
  have above : (Z n).val ≤ K := (le_iSup L n).trans hK
  have meets : hit n ⟨K,tK,pK⟩ := ⟨f,eq.symm ▸ hfV,hf⟩
  have got : hit n (Z (n+1)) := takeHit n (Z n) ⟨K,tK,pK⟩ above meets
  obtain ⟨g,hg,mg⟩ := got
  rw [eq] at hg
  exact sub hg (inc (le_iSup L (n+1)) mg)

theorem Tower.exists_maximal_L2 (μ : @Measure Ω m)
    [SeparableSpace (Lp ℝ 2 μ)] (T : ℕ → Ω → Ω) {B : MeasurableSpace Ω} (hb : B ≤ m) :
    ∃ H, Tower μ T B H ∧ H ≤ m ∧ ∀ K, H ≤ K → Tower μ T B K →
      ∀ f : Lp ℝ 2 μ, AEStronglyMeasurable[K] f μ → AEStronglyMeasurable[H] f μ := by
  obtain ⟨H,ht,_,hm,h⟩ := Tower.exists_maximal_L2_with μ T hb (fun _ => True)
    trivial (fun _ _ => trivial)
  exact ⟨H,ht,hm,fun K hK tK => h K hK tK trivial⟩

/-- The maximality concerns completions. Literal equality of the two
sigma fields would be stronger than the L² argument supplies. -/
theorem Tower.exists_maximal (μ : @Measure Ω m) [IsFiniteMeasure μ]
    [SeparableSpace (Lp ℝ 2 μ)] (T : ℕ → Ω → Ω) :
    ∃ H, Tower μ T ⊥ H ∧ H ≤ m ∧ ∀ K, H ≤ K → Tower μ T ⊥ K →
      ∀ s : Set Ω, MeasurableSet[K] s → ∃ t : Set Ω, MeasurableSet[H] t ∧ s =ᵐ[μ] t := by
  obtain ⟨H,ht,hm,h⟩ := Tower.exists_maximal_L2 μ T (B := ⊥) bot_le
  refine ⟨H,ht,hm,?_⟩
  intro K hK tK s hs
  have km := (tK.bounds bot_le).2
  let f := indicatorConstLp 2 (km s hs) (measure_ne_top μ s) (1 : ℝ)
  have mf : AEStronglyMeasurable[K] f μ :=
    ⟨s.indicator (fun _ => 1),(@stronglyMeasurable_const _ _ K _ _).indicator hs,
      indicatorConstLp_coeFn⟩
  obtain ⟨g,mg,eg⟩ := h K hK tK f mf
  refine ⟨Function.support g,mg.measurableSet_support,?_⟩
  have ef : ⇑f =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  filter_upwards [ef.symm.trans eg] with x hx
  change (x ∈ s) = (g x ≠ 0)
  rw [← hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
