import Dynamics.AdvanceLabelsGrid
import Dynamics.AdvanceLabelsEvent

/-! # The actual-layout reduction with no predetermined shifts

First select a tuple of pieces, then color its time lattice, retaining
the full event mass across colors. On each active fibre and color we
use an arbitrary observed layout as reference. No approximation of
the selected rotation sets by their translates is necessary.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

/-- The only tests on an actual layout are the selected patches
and coefficients there and the label sum in the original fibre. -/
def SampleWitness (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (U A : Type) (_ : Fintype A) (_ : MeasurableSpace U)
    (μ : Measure U) (_ : IsProbabilityMeasure μ)
    (D : A → Setting J U) (E : A → PairTimes ι → Set U),
    (∀ a, (D a).Geometry μ) ∧ (∀ a, (D a).MarkedInput μ) ∧
    (∀ a x, MeasurableSet (E a x)) ∧
    (∀ a x, ∀ᵐ u ∂μ, u ∈ E a x → (D a).Sample u (readSlots e x)) ∧
    Positive (fun n => mean (twice (ρ n)) (fun x => ∑ a, μ.real (E a x)))

omit [Fintype ι] in
theorem StateWitness.sample (h : StateWitness ρ) : SampleWitness ρ := by
  obtain ⟨J,_,e,U,A,_,_,μ,_,D,E,geo,mark,meas,ret,pos⟩ := h
  refine ⟨J,inferInstance,e,U,A,inferInstance,inferInstance,μ,inferInstance,D,E,
    geo,mark,meas,?_,pos⟩
  intro a x
  filter_upwards [ret a x] with u hu hx
  obtain ⟨_,_,_,_,hs⟩ := hu hx
  exact hs

theorem SampleWitness.rotation (hl : ∀ n, Law (ρ n)) (h : SampleWitness ρ) :
    RotationWitness ρ := by
  obtain ⟨J,_,e,U,A,_,_,μ,_,D,E,geo,mark,meas,ret,pos⟩ := h
  have law n := double_prob (q := ρ n) (hl n)
  let v (a : A) (x : PairTimes ι) := μ.real (E a x)
  have b (a : A) (x) : v a x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,by simpa [v] using measureReal_mono (μ := μ) (Set.subset_univ (E a x))⟩
  have ps : Positive (fun n => ∑ a, mean (twice (ρ n)) (v a)) := by
    refine pos.mono fun n => le_of_eq ?_
    have hs (a : A) (_ : a ∈ Finset.univ) := (weighted (law n) (b a)).1
    unfold mean
    rw [← Summable.tsum_finsetSum hs]
    simp only [Finset.mul_sum,v]
  obtain ⟨a,hp⟩ := fixed_choice (fun a n => mean (twice (ρ n)) (v a))
    (fun a n => (weighted (law n) (b a)).2.1) ps
  obtain ⟨B,_,color,good⟩ := (D a).ae_sample_colors μ (readSlots e) (geo a) (mark a)
  let p : B → U → PairTimes ι → ℝ := fun k u x =>
    if color x = k then (E a x).indicator (fun _ => 1) u else 0
  refine ⟨J,inferInstance,e,U,B,inferInstance,inferInstance,μ,inferInstance,p,?_,?_,?_,?_⟩
  · intro k u x
    by_cases hc : color x = k
    · by_cases he : u ∈ E a x <;> simp [p,hc,he]
    · simp [p,hc]
  · intro k x
    by_cases h : color x = k
    · simp only [p,h,if_true]
      exact (measurable_const.indicator (meas a x)).aestronglyMeasurable
    · simp only [p,h,if_false]
      exact aestronglyMeasurable_const
  · intro k
    filter_upwards [good,ae_all_iff.mpr (ret a)] with u hu hr active
    refine hu k _ active ?_
    intro x hx
    change 0 < p k u x at hx
    by_cases hc : color x = k
    · refine ⟨hc,hr x ?_⟩
      by_contra hn
      simp [p,hn] at hx
    · simp [p,hc] at hx
  · have identity (x : PairTimes ι) : (∑ k, ∫ u, p k u x ∂μ) = v a x := by
      rw [Finset.sum_eq_single (color x)]
      · simp only [p,if_true]
        rw [integral_indicator (meas a x)]
        simp [v]
      · intro k _ h
        simp [p,Ne.symm h]
      · simp
    simp_rw [identity]
    exact hp

theorem SampleWitness.toLocalWitness (hl : ∀ n, Law (ρ n)) (h : SampleWitness ρ) :
    LocalWitness ρ := (h.rotation hl).toLocalWitness hl

end Dynamics.JointRotation
