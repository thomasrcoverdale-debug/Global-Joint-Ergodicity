import Dynamics.AdvanceLabelsSections
import Dynamics.JFlagship

/-! # Selection of one rotation fibre, followed by the common lattice construction

The input is an average of probabilities of events on actual layouts.
An empty event requires no choice of sections or marked names. The output
is the local witness used by the existing proof of exclusion.
-/
noncomputable section
open scoped Classical
open MeasureTheory Filter Topology
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

section Exchange
variable {A X Z : Type} [Fintype A] [Countable X] [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {q : X → ℝ}

/-- The layout law can have infinite support. -/
theorem rotation_exchange (hq : prob q) (p : Z → X → ℝ)
    (hb : ∀ z x, p z x ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ x, AEStronglyMeasurable (fun z => p z x) ν) :
    AEStronglyMeasurable (fun z => mean q (p z)) ν ∧
    mean q (fun x => ∫ z, p z x ∂ν) = ∫ z, mean q (p z) ∂ν := by
  let F (x : X) (z : Z) := q x * p z x
  have bound (x : X) (z : Z) : ‖F x z‖ ≤ q x := by
    rw [Real.norm_of_nonneg (show 0 ≤ F x z from mul_nonneg (hq.1 x) (hb z x).1)]
    exact mul_le_of_le_one_right (hq.1 x) (hb z x).2
  have hi x : Integrable (F x) ν :=
    (integrable_const (q x)).mono' ((hm x).const_mul _) (Eventually.of_forall (bound x))
  constructor
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset X))
      (f := fun s z => ∑ x ∈ s, F x z)
    · intro s
      exact (integrable_finset_sum s (fun x _ => hi x)).aestronglyMeasurable
    · exact Eventually.of_forall (fun z => (weighted hq (hb z)).1.hasSum)
  · have hs : Summable (fun x => ∫ z, ‖F x z‖ ∂ν) := by
      refine Summable.of_norm_bounded _ hq.2.summable ?_
      intro x
      simpa using norm_integral_le_of_norm_le_const (μ := ν)
        (f := fun z => ‖F x z‖) (C := q x) (Eventually.of_forall
          (fun z => by simpa using bound x z))
    simpa only [F,mean,integral_const_mul] using integral_tsum_of_summable_integral_norm hi hs

omit [Countable X] in
theorem rotation_sum (hq : prob q) (p : A → Z → X → ℝ)
    (hb : ∀ a z x, p a z x ∈ Set.Icc (0:ℝ) 1) :
    mean q (fun x => ∑ a, ∫ z, p a z x ∂ν) = ∑ a, mean q (fun x => ∫ z, p a z x ∂ν) := by
  have hi (a : A) (x : X) : (∫ z, p a z x ∂ν) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun z => (hb a z x).1),?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => p a z x)
      (C := (1:ℝ)) (Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (hb a z x).1]; exact (hb a z x).2))
    exact (le_abs_self _).trans (by simpa using h)
  unfold mean
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum (f := fun a x => q x * ∫ z, p a z x ∂ν)
    (fun a _ => (weighted hq (hi a)).1)
end Exchange

/-- Only a typical coordinate with positive averaged mass needs to
provide data. This permits arbitrary values on null fibres. -/
def RotationWitness (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (Z A : Type) (_ : Fintype A) (_ : MeasurableSpace Z)
    (ν : Measure Z) (_ : IsProbabilityMeasure ν) (p : A → Z → PairTimes ι → ℝ),
    (∀ a z x, p a z x ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ a x, AEStronglyMeasurable (fun z => p a z x) ν) ∧
    (∀ a, ∀ᵐ z ∂ν, (∃ x, 0 < p a z x) →
      RotationData (readSlots e) {x | 0 < p a z x}) ∧
    Positive (fun n => mean (twice (ρ n)) (fun x => ∑ a, ∫ z, p a z x ∂ν))

/-- After selection, one fixed component, rotation coordinate and tuple
suffice. No measurable selection of label lifts is used. -/
theorem RotationWitness.toLocalWitness (hl : ∀ n, Law (ρ n))
    (h : RotationWitness ρ) : LocalWitness ρ := by
  obtain ⟨J,_,e,Z,A,_,_,ν,_,p,b,meas,good,pos⟩ := h
  have law n := double_prob (q := ρ n) (hl n)
  have ex a n := rotation_exchange (law n) (p a) (b a) (meas a)
  have hb a n z := (weighted (law n) (b a z)).2
  have sum : Positive (fun n => ∑ a, ∫ z, mean (twice (ρ n)) (p a z) ∂ν) := by
    apply pos.mono
    intro n
    rw [rotation_sum (ν := ν) (law n) p b]
    exact le_of_eq (Finset.sum_congr rfl (fun a _ => (ex a n).2))
  obtain ⟨a,ha⟩ := fixed_choice (fun a n => ∫ z, mean (twice (ρ n)) (p a z) ∂ν)
    (fun a n => integral_nonneg (fun z => (hb a n z).1)) sum
  obtain ⟨z,hz,hpos⟩ := fixed_fiber (fun n z => mean (twice (ρ n)) (p a z))
    (fun n => (ex a n).1) (hb a) _ (good a) ha
  have active : ∃ x, 0 < p a z x := by
    by_contra! hzero
    have hp : p a z = fun _ => 0 := funext (fun x => le_antisymm (hzero x) (b a z x).1)
    apply hpos.not_zero
    simp [hp,mean,tendsto_const_nhds]
  have ht := (hz active).transported
  refine ⟨J,inferInstance,e,Unit,Unit,inferInstance,inferInstance,Measure.dirac (),
    inferInstance,fun _ _ => p a z,fun _ _ => b a z,fun _ _ => aestronglyMeasurable_const,
    fun _ => Eventually.of_forall (fun _ => ht),?_⟩
  simpa using hpos

end Dynamics.JointRotation
