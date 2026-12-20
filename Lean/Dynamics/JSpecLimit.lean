import Dynamics.JSpecSquare
import Dynamics.JSpecCompact
import Dynamics.JSpecFejer
import Dynamics.JSpecBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

local instance measJSpecLimit : MeasurableSpace Circle := borel Circle
local instance borelJSpecLimit : BorelSpace Circle := ⟨rfl⟩

theorem two_dimensional_measure (k : ZZ → ℂ) (hp : QPos k)
    (hsym : ∀ m, conj (k m) = k (-m)) :
    ∃ ν : Measure Bi, IsFiniteMeasure ν ∧ ∀ m, (∫ θ, plane θ m ∂ν) = k m := by
  obtain ⟨s,hs,ht⟩ := squares
  choose ν fin eq using fun n => fejer k hp hsym (s n)
  haveI : ∀ n, IsFiniteMeasure (ν n) := fin
  have mass (n) : (((ν n).real Set.univ : ℝ) : ℂ) = k 0 := by
    have eq0 := eq n 0
    rw [count_pairs] at eq0
    have ho : overlap (s n) 0 = 1 := by
      have h : ((s n).card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (hs n)).ne'
      unfold overlap
      rw [Finset.filter_true_of_mem (by intro a ha; simpa using ha),inv_mul_cancel₀ h]
    simpa [plane,ho] using eq0
  apply limit_moments k ν
  · intro n
    have he : (ν n).real Set.univ = (ν 0).real Set.univ :=
      Complex.ofReal_injective ((mass n).trans (mass 0).symm)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (ν n) _) (measure_ne_top (ν 0) _)).mp he
  · intro m
    simp only [eq,count_pairs]
    simpa using (ht m).mul_const (k m)
end Dynamics.JointRotation
