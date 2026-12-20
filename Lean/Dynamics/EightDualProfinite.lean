import Dynamics.EightDualAC
import Dynamics.JSepCompletion
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Every profinite limit is supported on the Haar-null diagonal

On the full profinite completion, the diagonal is defined by agreement
of the two integer coordinates modulo every positive integer. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
open JointRotation JointRotation.Offset Joint
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1900

variable {I : Type} (i j : I)

abbrev ProTimes (I : Type) := Hat (Multiplicative (Times I))
def proSample (t : Times I) : ProTimes I := intoHat _ (Multiplicative.ofAdd t)

def residues (n : ℕ) : Multiplicative (Times I) →* Multiplicative (ZMod (n+1)) where
  toFun t := Multiplicative.ofAdd ((t.toAdd i : ZMod (n+1)) - (t.toAdd j : ZMod (n+1)))
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change ((↑(x.toAdd i + y.toAdd i) - ↑(x.toAdd j + y.toAdd j)) : ZMod (n+1)) =
      (↑(x.toAdd i) - ↑(x.toAdd j)) + (↑(y.toAdd i) - ↑(y.toAdd j))
    simp only [Int.cast_add]
    ring

def residue (n : ℕ) : ProTimes I →* Multiplicative (ZMod (n+1)) :=
  (intoHat_extends _ _ (residues i j n)).choose

theorem residue_sample (n : ℕ) (t : Times I) :
    residue i j n (proSample t) = Multiplicative.ofAdd
      ((t i : ZMod (n+1)) - (t j : ZMod (n+1))) :=
  (intoHat_extends _ _ (residues i j n)).choose_spec.1 _

theorem residue_closed (n : ℕ) (z : Multiplicative (ZMod (n+1))) :
    IsClosed (residue i j n ⁻¹' {z}) :=
  (intoHat_extends _ _ (residues i j n)).choose_spec.2 z

def diagLevel (n : ℕ) : Set (ProTimes I) := residue i j n ⁻¹' {1}

def proDiagonal : Set (ProTimes I) := ⋂ n, diagLevel i j n

theorem level_clopen (n : ℕ) : IsClopen (diagLevel i j n)ᶜ := by
  refine ⟨?_, (residue_closed i j n 1).isOpen_compl⟩
  rw [show (diagLevel i j n)ᶜ =
    ⋃ z : {z : Multiplicative (ZMod (n+1)) // z ≠ 1}, residue i j n ⁻¹' {z.val} by
      ext x
      simp [diagLevel]]
  exact isClosed_iUnion_of_finite fun z : {z : Multiplicative (ZMod (n+1)) // z ≠ 1} =>
    residue_closed i j n z.val

theorem proDiagonal_null (ne : i ≠ j) :
    hatHaar (Multiplicative (Times I)) (proDiagonal i j) = 0 := by
  let μ := hatHaar (Multiplicative (Times I))
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))
  have sur : Function.Surjective (residue i j n) := by
    intro z
    refine ⟨proSample (Pi.single i (z.toAdd.val : ℤ)),?_⟩
    rw [residue_sample, Pi.single_eq_same, Pi.single_eq_of_ne ne.symm]
    simp
  have u := congrFun (haar_uniform μ (residue i j n) sur (residue_closed i j n)) 1
  simp only [residueLaw,uniform,Fintype.card_multiplicative,ZMod.card,Nat.cast_add,Nat.cast_one] at u
  exact (not_le_of_gt hn) ((measureReal_mono (Set.iInter_subset (diagLevel i j) n)).trans_eq u)

theorem proDiagonal_support {ρ : ℕ → Times I → ℝ}
    (equal : ∀ n t, ρ n t ≠ 0 → t i = t j)
    (ν : Measure (ProTimes I)) [IsProbabilityMeasure ν] (flat : Flat proSample ρ ν) :
    ν (proDiagonal i j)ᶜ = 0 := by
  unfold proDiagonal
  rw [Set.compl_iInter]
  apply measure_iUnion_null
  intro n
  let E := (diagLevel i j n)ᶜ
  let f : C(ProTimes I,ℝ) := ⟨E.indicator (fun _ => 1),
    (level_clopen i j n).continuous_indicator continuous_const⟩
  have zero (m : ℕ) : sample proSample (ρ m) f = 0 := by
    unfold sample
    trans ∑' _ : Times I, (0:ℝ)
    swap
    · simp
    apply tsum_congr
    intro t
    by_cases hz : ρ m t = 0
    · rw [hz,zero_mul]
    have out : proSample t ∉ E := by
      simp [E,diagLevel,residue_sample,equal m t hz]
    change ρ m t * E.indicator (fun _ => (1:ℝ)) (proSample t) = 0
    simp [out]
  have int0 := tendsto_nhds_unique (flat f)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (zero m).symm))
  exact (measureReal_eq_zero_iff (measure_ne_top ν E)).mp
    ((integral_indicator_one (level_clopen i j n).isClosed.measurableSet).symm.trans int0)

theorem log_profinite (s : ℕ → ℕ) (ν : Measure (ProTimes (Fin 2))) [IsProbabilityMeasure ν]
    (flat : Flat proSample (fun n => Kuca.empirical
      (fun r : ℕ => fun _ : Fin 2 => (Nat.log 2 (r+1) : ℤ)) (s n)) ν) :
    ν (proDiagonal (0 : Fin 2) 1)ᶜ = 0 ∧
      hatHaar (Multiplicative (Times (Fin 2))) (proDiagonal (0 : Fin 2) 1) = 0 := by
  refine ⟨proDiagonal_support _ _ ?_ ν flat, proDiagonal_null _ _ (by decide)⟩
  intro n t ht
  by_contra ne
  apply ht
  refine Finset.sum_eq_zero fun k _ => if_neg ?_
  intro e
  exact ne (by rw [e])

end Dynamics.ThreeDot
