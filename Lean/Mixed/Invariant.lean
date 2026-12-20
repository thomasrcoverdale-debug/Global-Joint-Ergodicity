import Mixed.Mean

/-! # Invariant events modulo null sets for endomorphisms -/

open MeasureTheory MeasurableSpace Filter
namespace Mixed
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- The ambient measurable events invariant up to a null set. -/
def aeInvariants (μ : Measure X) (T : X → X) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ T ⁻¹' A =ᵐ[μ] A
  measurableSet_empty := ⟨MeasurableSet.empty, EventuallyEq.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl, h.2.compl⟩
  measurableSet_iUnion _ h := by
    refine ⟨MeasurableSet.iUnion fun n => (h n).1, ?_⟩
    rw [Set.preimage_iUnion]
    exact EventuallyEq.countable_iUnion fun n => (h n).2

theorem invariant_representative (ht : MeasurePreserving T μ μ) {A : Set X}
    (ha : MeasurableSet A) (hi : T ⁻¹' A =ᵐ[μ] A) :
    ∃ B, MeasurableSet[invariants T] B ∧ B =ᵐ[μ] A := by
  obtain ⟨B, hb, e, h⟩ := ht.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
    ha.nullMeasurableSet hi
  exact ⟨B, measurableSet_invariants.mpr ⟨hb, h⟩, e⟩

variable [IsFiniteMeasure μ] {f : X → ℂ}

theorem setIntegral_invariants (ht : MeasurePreserving T μ μ) (hf : Integrable f μ)
    {A : Set X} (ha : MeasurableSet A) (hi : T ⁻¹' A =ᵐ[μ] A) :
    ∫ x in A, μ[f|invariants T] x ∂μ = ∫ x in A, f x ∂μ := by
  obtain ⟨B, hb, e⟩ := invariant_representative ht ha hi
  rw [← Measure.restrict_congr_set e]
  exact setIntegral_condExp (invariants_le T) hf hb

/-- Both conventions give the same conditional expectation almost everywhere. -/
theorem condExp_aeInvariants (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    μ[f|invariants T] =ᵐ[μ] μ[f|aeInvariants μ T] := by
  have sub : aeInvariants μ T ≤ ‹MeasurableSpace X› := fun _ h => h.1
  have inc : invariants T ≤ aeInvariants μ T :=
    fun _ h => ⟨h.1, EventuallyEq.of_eq h.2⟩
  exact ae_eq_condExp_of_forall_setIntegral_eq sub hf
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun _ h _ => setIntegral_invariants ht hf h.1 h.2)
    (stronglyMeasurable_condExp.mono inc).aestronglyMeasurable

end Mixed
