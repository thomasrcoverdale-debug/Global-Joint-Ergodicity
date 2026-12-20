import Dynamics.EightSeq

/-! # Uniformly weighted empirical averages including repeated tuples
The coefficient on a time is the sum of all its occurrence weights divided by
the length of the interval. A bound per occurrence therefore gives precisely
the domination needed by Theorem B. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence Offset
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600

variable {ι X : Type} [Fintype ι] (a : ι → ℕ → ℤ)
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

def pushWeights (N : ℕ) (w : ℕ → ℂ) (m : Times ι) : ℂ :=
  ∑ n ∈ range (N+1), if m = rows a n then w (n+1) / ((N+1:ℕ):ℂ) else 0

theorem push_bound (N : ℕ) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (m : Times ι) :
    ‖pushWeights a N w m‖ ≤ Kuca.empirical (rows a) N m := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases h : m = rows a n
  · simp only [if_pos h,norm_div,Complex.norm_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hw (n+1)) (Nat.cast_nonneg (α := ℝ) (N+1))
  · simp only [if_neg h,norm_zero,le_refl]

theorem push_apply (N : ℕ) (w : ℕ → ℂ) (g : Times ι → ℂ) :
    (∑' m, pushWeights a N w m * g m) =
      (∑ n ∈ range (N+1), w (n+1) * g (rows a n)) / ((N+1:ℕ):ℂ) := by
  let u (n : ℕ) (m : Times ι) :=
    (if m = rows a n then w (n+1) / ((N+1:ℕ):ℂ) else (0 : ℂ)) * g m
  have h (n : ℕ) : HasSum (u n) (w (n+1) * g (rows a n) / ((N+1:ℕ):ℂ)) := by
    have h' := hasSum_single (f := u n) (rows a n) (by intros m hm; simp [u,hm])
    simpa [u,div_mul_eq_mul_div] using h'
  simpa only [pushWeights,sum_mul,u,sum_div] using
    (hasSum_sum (s := range (N+1)) (fun n _ => h n)).tsum_eq

def sequenceAverage (N : ℕ) (w : ℕ → ℂ) (U : ι → Equiv.Perm X)
    (f : ι → X → ℂ) (x : X) : ℂ :=
  (∑ n ∈ range N, w (n+1) * ∏ i, f i ((U i ^ a i (n+1)) x)) / (N:ℂ)

omit [MeasurableSpace X] in
theorem complex_apply (N : ℕ) (w : ℕ → ℂ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) :
    complexAverage (pushWeights a N w) U f = sequenceAverage a (N+1) w U f := by
  funext x
  exact push_apply a N w (fun t => ∏ i, f i ((U i ^ t i) x))

def Weighted (μ : Measure X) (U : ι → Equiv.Perm X) (f : ι → X → ℂ)
    (g : ι → X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
    Real.sqrt (∫ x, ‖sequenceAverage a N w U f x -
      sequenceAverage a N w U g x‖ ^ 2 ∂μ) < ε

theorem weighted_sequence (ac : SubsequenceAC (Kuca.empirical (rows a)))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, EssentialTest μ (f i)) :
    Weighted a μ U f (fun i => μ[f i|eigenField μ U]) := by
  intro ε hε
  have h := (theorem_B (Kuca.empirical_law (rows a)) ac he hi co).1 f hf ε hε
  rw [eventually_atTop] at h ⊢
  obtain ⟨M,hM⟩ := h
  refine ⟨M+1,fun N hN w hw => ?_⟩
  obtain _|N := N
  · omega
  simpa only [complex_apply] using hM N (by omega) (pushWeights a N w) (push_bound a N w hw)

def Both (a : ι → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    ∀ F : ι → Y → ℂ, (∀ i, EssentialTest ν (F i)) →
      NormLimit a ν V F ∧ Weighted a ν V F (fun i => ν[F i|eigenField ν V])

theorem both_iff : Both a ↔ Fourier a := by
  constructor
  · intro h
    apply (kuca_problem_one a).mp
    intro Y _ ν _ V he hi co F hF
    exact (h ν V he hi co F hF).1
  intro h Y _ ν _ V he hi co F hF
  have ac := countableAC_iff_subsequence.mp
    (countableAC_of_cancel (Kuca.empirical_law (rows a)) ((fourier_iff a).mp h))
  exact ⟨(kuca_problem_one a).mpr h ν V he hi co F hF,weighted_sequence a ac he hi co hF⟩

end Dynamics.JointRotation.Sequences
