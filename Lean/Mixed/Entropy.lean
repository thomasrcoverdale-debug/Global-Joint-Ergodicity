import Mixed.Defs

/-! # Zero Kolmogorov–Sinai entropy

A finite partition is a map into a finite alphabet, with measurable fibers.
The atoms of the join of its first m pullbacks are the m-word fibers, including
empty fibers at zero cost. We express zero entropy by requiring entropy rate
zero for every such partition. Only the two-letter case enters the estimate.
-/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Mixed

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Shannon entropy of the joint partition observed at times 0 through m-1,
using the convention 0 log 0 = 0. -/
def partitionEntropy (μ : Measure X) (T : X → X) {α : Type} [Fintype α]
    (f : X → α) (m : ℕ) : ℝ :=
  ∑ b : Fin m → α,
    let q := μ.real {x | (fun j : Fin m => f (T^[j.val] x)) = b}
    (-q) * Real.log q

omit [MeasurableSpace X] in
/-- The word fiber is the intersection of the respective pullback atoms. -/
theorem partition_word_fiber {α : Type} (f : X → α) {m : ℕ} (b : Fin m → α) :
    {x | (fun j : Fin m => f (T^[j.val] x)) = b} =
      ⋂ j : Fin m, T^[j.val] ⁻¹' {x | f x = b j} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, funext_iff]

/-- Zero Kolmogorov–Sinai entropy in its finite-partition formulation. -/
def KSZero (μ : Measure X) (T : X → X) : Prop :=
  ∀ (α : Type) [Fintype α] (f : X → α), (∀ a, MeasurableSet {x | f x = a}) →
    Tendsto (fun m => partitionEntropy μ T f m / (m:ℝ)) atTop (𝓝 0)

theorem KSZero.binary (h : KSZero μ T) : ZeroEntropy μ T := by
  intro A ha
  apply h Bool (fun x => decide (x ∈ A))
  intro a
  cases a
  · rw [show {x | decide (x ∈ A) = false} = Aᶜ by ext x; simp]
    exact ha.compl
  · rw [show {x | decide (x ∈ A) = true} = A by ext x; simp]
    exact ha

end Mixed
