import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! A countable-coordinate factorization lemma, with arbitrary index set.
It avoids any separability hypothesis on the source probability space. -/

open MeasureTheory MeasurableSpace
noncomputable section
namespace Dynamics.JointRotation.Diagonal.Coding

variable {I X Y Z : Type} [MeasurableSpace Y] (a : I → X → Y)

def code (s : Set I) (x : X) (i : s) : Y := a i.val x

def field (s : Set I) : MeasurableSpace X :=
  MeasurableSpace.comap (code a s) inferInstance

theorem mono {s t : Set I} (h : s ⊆ t) : field a s ≤ field a t := by
  letI : MeasurableSpace X := field a t
  have hm : Measurable (code a t) := comap_measurable _
  have sub : Measurable (code a s) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply (⟨i.val,h i.property⟩ : t)).comp hm
  exact sub.comap_le

/-- Sets with countable coordinate support form a sigma field. -/
def supported : MeasurableSpace X where
  MeasurableSet' E := ∃ s : Set I, s.Countable ∧ MeasurableSet[field a s] E
  measurableSet_empty := ⟨∅,Set.countable_empty,(field a ∅).measurableSet_empty⟩
  measurableSet_compl := by
    rintro E ⟨s,hs,he⟩
    exact ⟨s,hs,he.compl⟩
  measurableSet_iUnion := by
    intro E he
    choose s hs hm using he
    refine ⟨⋃ n, s n,Set.countable_iUnion hs,?_⟩
    letI := field a (⋃ n, s n)
    exact MeasurableSet.iUnion fun n => mono a (Set.subset_iUnion s n) _ (hm n)

theorem coord (i : I) : Measurable[supported a] (a i) := by
  intro E he
  let j : ({i} : Set I) := ⟨i,rfl⟩
  exact ⟨{i},Set.countable_singleton _, (measurable_pi_apply j).comp
    (comap_measurable (code a {i})) he⟩

theorem factors [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {g : X → Z} (hg : Measurable[supported a] g) :
    ∃ s : Set I, s.Countable ∧ ∃ h : (s → Y) → Z, Measurable h ∧ g = h ∘ code a s := by
  have he (n : ℕ) : ∃ s : Set I, s.Countable ∧
      MeasurableSet[field a s] (g ⁻¹' natGeneratingSequence Z n) :=
    hg (measurableSet_natGeneratingSequence n)
  choose s hs hm using he
  let t := ⋃ n, s n
  have h : Measurable[field a t] g := by
    apply Measurable.of_le_map
    rw [← generateFrom_natGeneratingSequence Z]
    refine generateFrom_le ?_
    rintro _ ⟨n,rfl⟩
    exact mono a (Set.subset_iUnion s n) _ (hm n)
  exact ⟨t,Set.countable_iUnion hs,Measurable.exists_eq_measurable_comp (f := code a t) h⟩

end Dynamics.JointRotation.Diagonal.Coding
