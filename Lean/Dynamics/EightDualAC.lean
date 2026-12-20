import Dynamics.SixthDiagonalNorm
import Dynamics.AdvanceBridge

/-! # The equal-time example violates subsequential absolute continuity

A single countable product of circle characters of the difference has
infinite image, while every sampled equal-time row maps to the identity. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
open JointRotation JointRotation.Offset
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2100

variable {I : Type} (i j : I)

def difference : TorusHom I where
  toFun x n := Circle.exp (((x.toAdd i : ℝ) - (x.toAdd j : ℝ)) * Real.pi / (n:ℝ))
  map_one' := by
    funext n
    simp
  map_mul' x y := by
    funext n
    simp only [show (x*y).toAdd = x.toAdd + y.toAdd from rfl,Pi.add_apply,Int.cast_add,Pi.mul_apply,← Circle.exp_add]
    congr 1
    ring

theorem difference_infinite (ne : i ≠ j) : Infinite (difference i j).range.topologicalClosure := by
  let x := fun n : ℕ => observeHom (difference i j)
    (Multiplicative.ofAdd (Pi.single i (n:ℤ) : Times I))
  have read (n r : ℕ) : (x n).val r = Circle.exp ((n:ℝ) * Real.pi / (r:ℝ)) := by
    change Circle.exp ((((Pi.single i (n:ℤ) : Times I) i : ℝ) -
      ((Pi.single i (n:ℤ) : Times I) j : ℝ)) * Real.pi / (r:ℝ)) = _
    simp [Pi.single_apply,ne.symm]
  have distinct (n m : ℕ) (lt : n < m) : x n ≠ x m := by
    intro e
    have eq := congrArg (fun y : (difference i j).range.topologicalClosure => y.val (m-n)) e
    change (x n).val (m-n) = (x m).val (m-n) at eq
    rw [read,read,Nat.cast_sub lt.le] at eq
    have h : (m:ℝ) - (n:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
    apply Circle.exp_pi_ne_one
    have a : (m:ℝ)*Real.pi / (m-n) - (n:ℝ)*Real.pi / (m-n) = Real.pi := by
      rw [← sub_div,← sub_mul,mul_div_cancel_left₀ _ h]
    rw [← a,Circle.exp_sub,eq,div_self']
  apply Infinite.of_injective x
  intro n m h
  exact le_antisymm (le_of_not_gt fun e => distinct _ _ e h.symm)
    (le_of_not_gt fun e => distinct _ _ e h)

theorem infinite_torus_null (ψ : TorusHom I) (inf : Infinite ψ.range.topologicalClosure) :
    (torusTest ψ).law {(torusTest ψ).observe 0} = 0 := by
  let K := ψ.range.topologicalClosure
  letI : CompactSpace K :=
    isCompact_iff_compactSpace.mp ψ.range.isClosed_topologicalClosure.isCompact
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := (torusTest ψ).law
  letI : IsProbabilityMeasure μ := (torusTest ψ).probability
  letI : μ.IsHaarMeasure := by unfold μ torusTest; dsimp only; infer_instance
  change μ {(observeHom ψ (Multiplicative.ofAdd 0) : K)} = 0
  rw [show (Multiplicative.ofAdd (0 : Times I)) = 1 from rfl,map_one]
  by_contra hn
  have hit : μ Set.univ = ⊤ := Set.infinite_univ.meas_eq_top
    ⟨_,hn,fun z _ => (Measure.haar_singleton μ z).ge⟩
  exact (measure_ne_top μ _) hit

theorem equal_not_ac {ρ : ℕ → Times I → ℝ} (ne : i ≠ j) (law : ∀ n, Law (ρ n))
    (equal : ∀ n t, ρ n t ≠ 0 → t i = t j) : ¬ SubsequenceAC ρ := by
  intro ac
  let ψ := difference i j
  let Z := torusTest ψ
  let u := Z.observe 0
  have hit (n t) (h : ρ n t ≠ 0) : Z.observe t = u := by
    change observeHom ψ (Multiplicative.ofAdd t) = observeHom ψ (Multiplicative.ofAdd 0)
    apply Subtype.ext
    change difference i j (Multiplicative.ofAdd t) = difference i j (Multiplicative.ofAdd 0)
    funext k
    simp [difference,equal n t h]
  have flat : Flat Z.observe ρ (Measure.dirac u) := by
    intro f
    rw [integral_dirac]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    unfold sample
    have h := ((law n).2.mul_right (f u)).tsum_eq
    rw [one_mul] at h
    refine h.symm.trans (tsum_congr fun t => ?_)
    by_cases hz : ρ n t = 0
    · simp [hz]
    · rw [hit n t hz]
  have abs := ac ψ id strictMono_id (Measure.dirac u) flat
  have eq := abs (infinite_torus_null ψ (difference_infinite i j ne))
  exact one_ne_zero ((Measure.dirac_apply_of_mem (Set.mem_singleton u)).symm.trans eq)

theorem log_not_ac :
    ¬ SubsequenceAC (Kuca.empirical
      (fun n : ℕ => fun _ : Fin 2 => (Nat.log 2 (n+1) : ℤ))) := by
  refine equal_not_ac 0 1 (by decide) (Kuca.empirical_law _) ?_
  intro n t ht
  by_contra ne
  apply ht
  refine Finset.sum_eq_zero fun k _ => if_neg ?_
  intro e
  exact ne (by rw [e])

end Dynamics.ThreeDot
