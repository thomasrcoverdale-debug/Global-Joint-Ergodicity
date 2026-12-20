import Dynamics.FourthCoding

/-! # Reading events in the join of two coded fields -/
open MeasureTheory Filter
open scoped Classical
namespace Dynamics.JointRotation.Join.FactorCode

variable {X : Type} {H D : MeasurableSpace X} [m : MeasurableSpace X] {μ : Measure X}
    {b u : X → ℕ → Bool}

private def readablePair (μ : Measure X) (b u : X → ℕ → Bool) : MeasurableSpace X where
  MeasurableSet' S := ∃ C : Set ((ℕ → Bool) × (ℕ → Bool)), MeasurableSet C ∧
    ∀ᵐ x ∂μ, x ∈ S ↔ (b x,u x) ∈ C
  measurableSet_empty := ⟨∅,MeasurableSet.empty,ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro S ⟨C,mC,h⟩
    exact ⟨Cᶜ,mC.compl,h.mono fun _ e => not_congr e⟩
  measurableSet_iUnion := by
    intro S hS
    choose C mC h using hS
    refine ⟨⋃ n, C n,MeasurableSet.iUnion mC,?_⟩
    filter_upwards [ae_all_iff.mpr h] with x hx
    simp only [Set.mem_iUnion,hx]

theorem pair_event (hb : FactorCode μ H b) (hu : FactorCode μ D u)
    {S : Set X} (hs : MeasurableSet[H ⊔ D] S) :
    ∃ C : Set ((ℕ → Bool) × (ℕ → Bool)), MeasurableSet C ∧
      ∀ᵐ x ∂μ, x ∈ S ↔ (b x,u x) ∈ C := by
  have le : H ⊔ D ≤ readablePair μ b u := by
    apply sup_le
    · intro A hA
      obtain ⟨_,⟨B,mB,rfl⟩,e⟩ := hb.events A hA
      exact ⟨Prod.fst ⁻¹' B,measurable_fst mB,e.mem_iff⟩
    · intro A hA
      obtain ⟨_,⟨U,mU,rfl⟩,e⟩ := hu.events A hA
      exact ⟨Prod.snd ⁻¹' U,measurable_snd mU,e.mem_iff⟩
  exact le S hs

end Dynamics.JointRotation.Join.FactorCode
