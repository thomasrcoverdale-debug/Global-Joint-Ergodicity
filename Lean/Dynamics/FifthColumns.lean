import Dynamics.FifthSaturationCell

/-! # Conditioning the entire family of column parameters in (11)
First condition on the common label together with the retained row.
Every individual conditional law uses only that same label and the
parameter of its intersection. -/
open MeasureTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1200

section
variable {Ω I : Type} [Fintype I]
    {R Q C U : I → MeasurableSpace Ω}
    {P Z : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ProductLaw.parameters_on_row (law : ProductLaw μ P R (fun _ => P))
    (hp : P ≤ m) (hz : Z ≤ m) (hr : ∀ i, R i ≤ m) (hq : ∀ i, Q i ≤ R i)
    (pq : ∀ i, P ≤ Q i) (cr : ∀ i, C i ≤ R i) (cz : ∀ i, C i ≤ Z)
    (uc : ∀ i, U i ≤ C i) (uq : ∀ i, U i ≤ Q i)
    (hs : Stable μ Z (P ⊔ ⨆ i, R i) (⨆ i, C i))
    (hu : ∀ i, Stable μ (C i) (Q i) (U i)) :
    ProductLaw μ (P ⊔ Z) Q (fun i => P ⊔ U i) := by
  have law' := law.add_row hp hz hr (fun i => (pq i).trans (hq i)) (fun _ => le_rfl)
    cr cz ((iSup_mono (fun i => le_sup_right (a := P) (b := C i))).trans le_sup_right) hs
  intro F hm hb
  refine (law' F (fun i => (hm i).mono (hq i)) hb).trans ?_
  have eq (i) : μ[F i|P ⊔ C i] =ᵐ[μ] μ[F i|P ⊔ U i] := by
    obtain ⟨b,hb'⟩ := hb i
    have qi := (hq i).trans (hr i)
    have hi : Integrable (F i) μ := (integrable_const b).mono'
      ((hm i).mono qi).aestronglyMeasurable hb'
    have e := missing_step qi ((cr i).trans (hr i)) (sup_le (pq i) (uq i))
      le_sup_right (hu i) (hm i) hi
    rwa [sup_assoc,sup_eq_right.mpr (uc i)] at e
  filter_upwards [ae_all_iff.mpr eq] with x hx
  simp only [Finset.prod_apply,hx]

theorem ProductLaw.row_trim (law : ProductLaw μ Z Q U)
    (hz : Z ≤ m) (hp : P ≤ Z) (hu : ∀ i, U i ≤ P) :
    ProductLaw μ P Q U := by
  intro F hm hb
  have g : StronglyMeasurable[P] (∏ i, μ[F i|U i]) :=
    Finset.stronglyMeasurable_prod' _ fun i _ => stronglyMeasurable_condExp.mono (hu i)
  have e := law F hm hb
  exact (condExp_condExp_of_le hp hz (f := ∏ i, F i) (μ := μ)).symm.trans
    ((condExp_congr_ae e).trans (condExp_of_aestronglyMeasurable' (hp.trans hz)
      g.aestronglyMeasurable (integrable_condExp.congr e)))
end

namespace Ordered.Axis
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (X : Obj D) (n : ℕ) (c : I) (J : Finset I)

abbrev commonLabel := (D.earlier (n+1)).read X.val

theorem beta_le_col (j : I) : commonLabel X n ≤ colP X n j := by
  unfold commonLabel
  rw [← X.property.common (n+1) j]
  exact MeasurableSpace.comap_mono (X.property.included _)

theorem selected_columns (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c)
    (hj : J ⊂ D.support) :
    ProductLaw (X.val.base.L (n+2)).μ (commonLabel X n ⊔ a.slice X (n+1) c)
      (fun j : J => colP X n j) (fun j : J => commonLabel X n ⊔ a.meetP X n c j) := by
  by_cases hne : J.Nonempty
  swap
  · haveI : IsEmpty (↥J) := ⟨fun i => hne ⟨i.val,i.property⟩⟩
    intro F _ _
    have sub : commonLabel X n ⊔ a.slice X (n+1) c ≤ (X.val.base.L (n+2)).m :=
      sup_le ((X.property.restrictLabel (D.last (n+1) D.reference)).trans
        ((X.property.included _).trans (X.val.base.L _).sub))
          (X.val.base.preserve (a.first (n+1) c)).measurable.comap_le
    simp only [Finset.univ_eq_empty,Finset.prod_empty]
    exact Filter.EventuallyEq.of_eq (condExp_const sub (1:ℝ))
  have law : ProductLaw (X.val.base.L (n+2)).μ (commonLabel X n)
      (fun j : J => colFull X n j) (fun _ => commonLabel X n) := by
    have low := X.property.lower (n+1) J hj
    simp_rw [X.property.common] at low
    exact low
  have hp : commonLabel X n ≤ (X.val.base.L (n+2)).m :=
    (X.property.restrictLabel (D.last (n+1) D.reference)).trans
      ((X.property.included _).trans (X.val.base.L _).sub)
  apply law.parameters_on_row (C := fun j : J => a.meetFull X n c j)
    hp (X.val.base.preserve _).measurable.comap_le
    (fun j => (X.val.base.preserve (D.last (n+1) j)).measurable.comap_le)
    (fun _ => MeasurableSpace.comap_mono (X.val.base.L (n+1)).sub)
    (fun j => beta_le_col X n j) _ _
    (fun _ => MeasurableSpace.comap_mono (X.val.base.L n).sub)
    (fun j => a.meetP_col X n c j) _
    (fun j => a.shared_param X n c j h.sat closed ok)
  · intro j
    change a.meetFull X n c j ≤ colFull X n j
    unfold meetFull meet
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (X.val.base.preserve (a.first n c)).measurable.comap_le
  · intro j
    change a.meetFull X n c j ≤ a.slice X (n+1) c
    unfold meetFull
    rw [a.meet_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (X.val.base.preserve (D.last n j)).measurable.comap_le
  · obtain ⟨j,hj'⟩ := hne
    have hb : commonLabel X n ≤ ⨆ i : J, colFull X n i :=
      ((beta_le_col X n j).trans (MeasurableSpace.comap_mono (X.val.base.L _).sub)).trans
        (le_iSup (fun i : J => colFull X n i) ⟨j,hj'⟩)
    rw [sup_eq_right.mpr hb]
    have e := a.row_seen X n c h closed ok (.inr J)
    change Stable _ _ (⨆ i : J, (X.val.base.L (n+1)).m.comap
        (X.val.base.face (a.lift (D.last n i))))
      ((⨆ i : J, (X.val.base.L n).m.comap (X.val.base.face (D.last n i))).comap
        (a.row X (n+1) c)) at e
    simp only [a.liftLast,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,
      ← a.meet_eq] at e
    exact e

end Ordered.Axis
end Dynamics.JointRotation.Join.Saturation.Inverse
