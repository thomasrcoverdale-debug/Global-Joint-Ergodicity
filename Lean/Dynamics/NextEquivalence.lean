import Dynamics.NextScale
import Dynamics.NextPure
import Dynamics.NextWeak
import Dynamics.NextFactor
import Dynamics.AdvanceFlagship

/-! Three equivalent tests for convergence of dominated complex averages.
The uniform estimate implies the equivalence. The one-map and
pure-point cases require no construction of a joining. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Convergence
open Diagonal Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ls : ℕ → Times ι → ℂ}
  {ρ : ℕ → Times ι → ℝ} {C : ℝ}

theorem FourierTest.strong (test : FourierTest μ U ls)
    (red : UniformReduction μ U ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : StrongTest μ U ls := by
  have hu i := Pres.of_ergodic (he i) (hi i)
  refine norm_normalize d hu ?_
  intro f hf bf
  apply norm_project red d hu hf bf
  exact test.pure d hu fun i => ⟨⟨project_meas μ U _,1,zero_le_one,project_bound μ U _⟩,
    project_poly he hi co i _⟩

theorem tests_of_uniform (red : UniformReduction μ U ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    (WeakTest μ U ls ↔ StrongTest μ U ls) ∧ (StrongTest μ U ls ↔ FourierTest μ U ls) :=
  pure_tests d he hi (fun h => h.strong red d he hi co)

theorem tests_singleton [Unique ι] (ac : CountableAC ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹) :
    (WeakTest μ U ls ↔ StrongTest μ U ls) ∧ (StrongTest μ U ls ↔ FourierTest μ U ls) :=
  tests_of_uniform (uniform_singleton (fun n => (d n).law) ac
    (fun i => Pres.of_ergodic (he i) (hi i))) d he hi
    (fun i j => by rw [Subsingleton.elim i j])

theorem tests_discrete (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (hp : ∀ i g, BM g → Pure μ (U i) g) :
    (WeakTest μ U ls ↔ StrongTest μ U ls) ∧ (StrongTest μ U ls ↔ FourierTest μ U ls) :=
  pure_tests d he hi (fun h _ hf => h.pure d
    (fun i => Pres.of_ergodic (he i) (hi i)) (fun i => hp i _ (hf i)))

theorem tests_of_global (h : Global ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    (WeakTest μ U ls ↔ StrongTest μ U ls) ∧ (StrongTest μ U ls ↔ FourierTest μ U ls) :=
  tests_of_uniform (uniform_of_global (fun n => (d n).law) h he hi co) d he hi co

theorem theorem_B_from_shifts (ac : CountableAC ρ) (hl : ∀ n, Law (ρ n))
    (construct : ShiftLifts ι) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    UniformReduction μ U ρ ∧ ∀ (C : ℝ) (l : ℕ → Times ι → ℂ), 0 ≤ C →
      (∀ n m, ‖l n m‖ ≤ C * ρ n m) →
      (WeakTest μ U l ↔ StrongTest μ U l) ∧ (StrongTest μ U l ↔ FourierTest μ U l) := by
  have red := uniform_from_shifts hl ac construct he hi co
  exact ⟨red,fun C _ hc hd => tests_of_uniform red (C := C) (fun n => ⟨hl n,hc,hd n⟩) he hi co⟩

end Dynamics.JointRotation.Convergence
