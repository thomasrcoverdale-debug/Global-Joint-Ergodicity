import Mixed.Defs

/-! # Binary word distributions -/

open MeasureTheory
open scoped Classical
noncomputable section
namespace Mixed

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem measWord {T : X → X} {A : Set X} (ht : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (m : ℕ) : Measurable (word T A m) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_to_bool
  convert hA.preimage (ht.iterate j.val).measurable using 1
  ext x
  simp [word]

theorem sum_mass [IsProbabilityMeasure μ] {m : ℕ} {w : X → Fin m → Bool}
    (hw : Measurable w) : ∑ b, mass μ w b = 1 := by
  change ∑ b, μ.real (w ⁻¹' {b}) = 1
  rw [sum_measureReal_preimage_singleton Finset.univ (fun b _ => hw (measurableSet_singleton b)),
    Finset.coe_univ, Set.preimage_univ, measureReal_univ_eq_one]

theorem mass_comp {m : ℕ} {w : X → Fin m → Bool} {U : X → X}
    (hw : Measurable w) (hu : MeasurePreserving U μ μ) (b : Fin m → Bool) :
    mass μ (w ∘ U) b = mass μ w b :=
  hu.measureReal_preimage (hw (measurableSet_singleton b)).nullMeasurableSet

end Mixed
