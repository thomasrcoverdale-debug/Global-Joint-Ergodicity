import Dynamics.SevenSyncRow

/-! # Changing all labels and the row law by the same time

A matched tuple is transported by composing its symbols with the
inverse time and then changing phases slot by slot.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.MatchingRow
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ρ : Measure Q} {κ : Kernel U Y}
  {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
  {A : Set Q} {t s : I → U} {σ τ : Measure (I → Y)} {T : Y ≃ᵐ Y}

theorem push_assignment (r : MatchingRow ρ κ L D E A s τ)
    (joint : MeasurePreserving (fun y i => T (y i)) σ τ)
    (cell : ∀ i, MeasurePreserving T (κ (t i)) (κ (s i)))
    {w v : I → Option N}
    (hw : Assignment ρ L D E A t σ w)
    (hv : ∀ i, eligible ρ D E A (s i) (v i))
    (line : ∀ i, LineEq (κ (t i)) (fun x => symbol L (v i) (T x)) (symbol L (w i))) :
    Assignment ρ L D E A s τ v := by
  have inv : MeasurePreserving (fun y i => T.symm (y i)) τ σ :=
    MeasurePreserving.symm (MeasurableEquiv.piCongrRight (π := fun _ : I => Y)
      (π' := fun _ => Y) (fun _ => T)) joint
  obtain ⟨m,u,c,hc,prod⟩ := hw.2
  have ex : ExactProduct τ (fun i x => symbol L (w i) (T.symm x)) :=
    ⟨fun i => (m i).comp T.symm.measurable,fun i _ => u i _,c,hc,inv.quasiMeasurePreserving.ae prod⟩
  apply r.change_phase ex hv
  intro i
  simpa only [MeasurableEquiv.apply_symm_apply] using (line i).pull ((cell i).symm T)

end Dynamics.JointRotation.Join.Profiles.MatchingRow
