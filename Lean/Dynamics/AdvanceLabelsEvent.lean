import Dynamics.AdvanceLabelsState
import Dynamics.AdvanceLabelsWitness

/-! # The event on actual layouts is sufficient

A finite union of retained events of positive upper averaged mass
produces the witness excluded by Fourier cancellation. Events may be
specified directly on the state space, before disintegration over
rotation coordinates. In particular the final reduction does not
require measurable choices of representatives of a field of groups.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

/-- Conditions before selecting a single rotation fibre. The weights
are genuine probabilities of sets. Their total only needs to have
a positive upper limit, with overlaps allowed. -/
def StateWitness (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (U A : Type) (_ : Fintype A) (_ : MeasurableSpace U)
    (μ : Measure U) (_ : IsProbabilityMeasure μ)
    (D : A → Setting J U) (E : A → PairTimes ι → Set U),
    (∀ a, (D a).Geometry μ) ∧ (∀ a, (D a).MarkedInput μ) ∧
    (∀ a x, MeasurableSet (E a x)) ∧
    (∀ a x, ∀ᵐ u ∂μ, u ∈ E a x → (D a).Retained u (readSlots e x)) ∧
    Positive (fun n => mean (twice (ρ n)) (fun x => ∑ a, μ.real (E a x)))

theorem StateWitness.rotation (h : StateWitness ρ) : RotationWitness ρ := by
  obtain ⟨J,_,e,U,A,_,_,μ,_,D,E,geo,mark,meas,ret,pos⟩ := h
  let p : A → U → PairTimes ι → ℝ := fun a u x => (E a x).indicator (fun _ => 1) u
  refine ⟨J,inferInstance,e,U,A,inferInstance,inferInstance,μ,inferInstance,p,
    ?_,?_,?_,?_⟩
  · intro a u x
    by_cases h : u ∈ E a x <;> simp [p,h]
  · intro a x
    exact (measurable_const.indicator (meas a x)).aestronglyMeasurable
  · intro a
    have good := (D a).ae_rotation_data μ (readSlots e) (geo a) (mark a)
    filter_upwards [good,ae_all_iff.mpr (ret a)] with u hu hr active
    refine hu _ active ?_
    intro x hx
    apply hr x
    by_contra hn
    change 0 < p a u x at hx
    simp [p,hn] at hx
  · have eq (a : A) (x : PairTimes ι) : (∫ u, p a u x ∂μ) = μ.real (E a x) := by
      unfold p
      rw [integral_indicator (meas a x)]
      simp
    simp_rw [eq]
    exact pos

theorem StateWitness.toLocalWitness (hl : ∀ n, Law (ρ n)) (h : StateWitness ρ) :
    LocalWitness ρ := h.rotation.toLocalWitness hl

omit [Fintype ι] in
/-- A sampled event retained with a uniform positive fraction suffices.
The event may be unbounded in time and the laws may have infinite support. -/
theorem positive_retained {U A : Type} [Fintype A] [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] (hl : ∀ n, Law (ρ n))
    (E : A → PairTimes ι → Set U) (S : Set (PairTimes ι))
    (pos : Positive (fun n => mass (twice (ρ n)) S)) {c : ℝ} (hc : 0 < c)
    (ret : ∀ x ∈ S, c ≤ ∑ a, μ.real (E a x)) :
    Positive (fun n => mean (twice (ρ n)) (fun x => ∑ a, μ.real (E a x))) := by
  obtain ⟨δ,hδ,freq⟩ := pos
  refine ⟨c*δ,mul_pos hc hδ,freq.mono ?_⟩
  intro n hn
  have law := double_prob (q := ρ n) (hl n)
  let q := twice (ρ n)
  let f := S.indicator (fun _ => (1:ℝ))
  have sf : Summable (fun x => q x * f x) := (weighted (q := q) law (u := f)
    (fun x => by by_cases h : x ∈ S <;> simp [f,h])).1
  have se : Summable (fun x => q x * ∑ a, μ.real (E a x)) := by
    simp only [Finset.mul_sum]
    apply summable_sum
    intro a _
    exact (weighted (q := q) law (u := fun x => μ.real (E a x))
      (fun x => ⟨measureReal_nonneg,by simpa using (measureReal_mono (μ := μ) (Set.subset_univ (E a x)))⟩)).1
  apply (mul_le_mul_of_nonneg_left hn hc.le).trans
  change c * (∑' x, q x * f x) ≤ _
  rw [← tsum_mul_left]
  apply (sf.mul_left c).tsum_le_tsum _ se
  intro x
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (law.1 _)
  by_cases h : x ∈ S
  · simpa [f,h] using ret x h
  · have h0 : 0 ≤ ∑ a, μ.real (E a x) := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
    simpa [f,h] using h0

end Dynamics.JointRotation
