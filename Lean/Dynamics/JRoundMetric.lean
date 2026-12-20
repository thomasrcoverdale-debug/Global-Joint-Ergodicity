import Dynamics.JRoundBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
variable {J : Type} [Fintype J]
open scoped Classical

def unitDiscrete (B : Type) : MetricSpace B where
  dist x y := if x = y then 0 else 1
  dist_self x := if_pos rfl
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    by_cases e : x = y
    · subst y; simp
    · split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    split_ifs at h <;> simp_all

theorem unitDiscrete_left (B : Type) [Group B] (a b c : B) :
    letI := unitDiscrete B
    dist (a*b) (a*c) = dist b c := by
  change (if a*b = a*c then (0:ℝ) else 1) = (if b = c then 0 else 1)
  simp

theorem unitDiscrete_lt (B : Type) (x y : B) :
    letI := unitDiscrete B
    dist x y < 1 → x = y := by
  change (if x = y then (0:ℝ) else 1) < 1 → x = y
  split <;> simp_all

omit [Fintype J] in
theorem vert_compact (c : Coordinates J) (M : ℕ) [NeZero M] : CompactSpace (Vert c M) := by
  letI : Fact (0 < (M:ℝ)) := ⟨by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)⟩
  exact (inferInstance : CompactSpace (∀ j, c.I j → AddCircle (M:ℝ)))
end Dynamics.JointRotation
