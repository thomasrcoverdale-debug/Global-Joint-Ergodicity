import Dynamics.SixthLatticeMinimal
import Dynamics.JoinKron

/-! # Independent doubled layouts as a single sampling law
A lattice point records its first and second copies at the two summands.
The bijection preserves the full graph, expectation and every event mass. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

def packTimes (ι : Type) : PairTimes ι ≃ Times (Slots ι) where
  toFun := slot
  invFun := fun t => (fun i => t (.inl i),fun i => t (.inr i))
  left_inv _ := rfl
  right_inv t := by funext j; cases j <;> rfl

variable {ι X : Type}

def packed (q : Times ι → ℝ) (t : Times (Slots ι)) : ℝ :=
  twice q ((packTimes ι).symm t)

theorem packed_slot (q : Times ι → ℝ) (p : PairTimes ι) :
    packed q (slot p) = twice q p := rfl

theorem packed_law {q : Times ι → ℝ} (h : Law q) : Law (packed q) := by
  have hd := double_prob (q := q) h
  refine ⟨fun t => hd.1 ((packTimes ι).symm t),?_⟩
  exact (packTimes ι).hasSum_iff.mp (show HasSum (packed q ∘ packTimes ι) 1 from hd.2)

theorem packed_expect (q : Times ι → ℝ) (F : Times (Slots ι) → ℂ) :
    expect (packed q) F = expect (twice q) (fun p => F (slot p)) := by
  exact ((packTimes ι).tsum_eq (fun t => (packed q t : ℂ) * F t)).symm

theorem packed_mean (q : Times ι → ℝ) (F : Times (Slots ι) → ℝ) :
    Joint.Strip.mean (packed q) F = Joint.Strip.mean (twice q) (fun p => F (slot p)) := by
  exact ((packTimes ι).tsum_eq (fun t => packed q t * F t)).symm

theorem packed_mass (q : Times ι → ℝ) (E : Set (Times (Slots ι))) :
    Joint.Strip.mass (packed q) E = Joint.Strip.mass (twice q) (slot ⁻¹' E) := by
  unfold Joint.Strip.mass
  rw [packed_mean]
  apply congrArg (Joint.Strip.mean (twice q))
  funext p
  by_cases h : slot p ∈ E <;> simp [h]

variable [MeasurableSpace X] {μ : Measure X} {U : ι → Equiv.Perm X}
    {ρ : ℕ → Times ι → ℝ}

theorem packed_test_iff [Fintype ι] (f : Tests ι X) :
    Single.Test μ (useMap U) (fun n => packed (ρ n)) f ↔
      Tendsto (sample μ U ρ univ f) atTop (𝓝 (product μ univ f)) := by
  unfold Single.Test
  simp_rw [packed_expect]
  rfl

variable [IsProbabilityMeasure μ]

theorem packed_pairs (hl : ∀ n, Law (ρ n)) (hp : PairTests μ U ρ) :
    Single.Pairs μ (useMap U) (fun n => packed (ρ n)) := by
  intro i j ne f g hf hg
  let F : Tests ι X := fun k => if k = j then g else f
  have hF (k) : BM (F k) := by
    unfold F
    split
    · exact hg
    · exact hf
  have test := pair_independent hl hp i j ne F hF
  unfold sample values row graph at test
  simp_rw [packed_expect]
  simpa [product,F,ne] using test

theorem packed_projected [Fintype ι] (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (pure : PureTests μ U ρ) :
    Single.Projected μ (useMap U) (fun n => packed (ρ n)) Set.univ := by
  intro f _ hf
  exact (packed_test_iff f).mpr
    (pure_marginal hl he hi pure univ (fun j => hf j (Set.mem_univ _)))

end Dynamics.JointRotation.Join
