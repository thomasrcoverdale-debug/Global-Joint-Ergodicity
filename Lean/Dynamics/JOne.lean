import Dynamics.JSpecTilt
import Dynamics.JOneBound
import Dynamics.JOneCenter
import Dynamics.JOneEigen
import Dynamics.JOneSecond
import Dynamics.JRotationEquiv
import Dynamics.JOneBase
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ} {V : Equiv.Perm X}


/-- One arbitrary bounded input, with pure-point approximation required only
in the other slots. No commutation hypothesis occurs in this proof. -/
theorem one_arbitrary (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (i : ι) {f : ι → X → ℂ} (hf : ∀ j, BM (f j))
    (ha : ∀ j, j ≠ i → Approx μ (U j) (f j)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ j, ∫ y, f j y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  apply extend_centered hl hc he hi i hf ha
  intro g hg eg hz
  refine good_one_eigen hl hc he hi i hg eg hz ?_
  intro θ ht
  have hv := Pres.of_ergodic (he i) (hi i)
  refine tilted_limit hl hv i θ (hg i) ?_ hz
  intro w hw hb hwz
  exact tilted_second hl hc hv i θ hw hb
    (tilt_slots (auto_spectrum μ (he i) (hi i) hv (Commute.refl _) w hw hwz) i θ ht)

def OneGlobal (i : ι) (r : ℕ → Times ι → ℝ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : ι → Equiv.Perm Y), (∀ j, Ergodic (T j) ν) → (∀ j, Measurable ⇑(T j)⁻¹) →
    ∀ g : ι → Y → ℂ, (∀ j, BM (g j)) → (∀ j, j ≠ i → Approx ν (T j) (g j)) →
      Tendsto (fun n => ∫ x, ‖average (r n) T g x - ∏ j, ∫ y, g j y ∂ν‖ ^ 2 ∂ν)
        atTop (𝓝 0)

theorem one_iff_fourier (hl : ∀ n, Law (ρ n)) (i : ι) : OneGlobal i ρ ↔ Cancels ρ := by
  constructor
  · intro h
    apply (pure_iff_fourier hl).mp
    intro Y _ ν _ T he hi g hg
    exact h ν T he hi g (fun j => (hg j).1) (fun j _ => hg j)
  · intro hf Y _ ν _ T he hi g hg ha
    exact one_arbitrary hl hf he hi i hg ha

theorem singleton_iff_fourier [Unique ι] (hl : ∀ n, Law (ρ n)) :
    Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ T he hi _ g hm hb
  exact one_arbitrary hl hc he hi default (fun j => ⟨hm j,1,zero_le_one,hb j⟩)
    (fun j ne => (ne (Subsingleton.elim j default)).elim)
end Dynamics.JointRotation

