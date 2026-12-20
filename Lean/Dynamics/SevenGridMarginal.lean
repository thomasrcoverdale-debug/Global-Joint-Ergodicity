import Dynamics.SixthTransportRaw
import Dynamics.PlusBeta
import Dynamics.FifthColumnLaw

/-! # Both face marginals when the two globals of the square are fixed -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane.Shared Relative
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1400

variable {I : Type} {S : Scheme} {D : Layout S I}
    (a : Axis D) (B : Obj D)

abbrev rowGlobal (i : D.support) := (B.val.label 1).comap (a.row B 1 i)
abbrev globals (r : D.support) := commonLabel B 0 ⊔ a.rowGlobal B r

theorem rowGlobal_eq (i r : D.support) (h : D.sameLabel (a.first 1 i) (a.first 1 r)) :
    a.rowGlobal B i = a.rowGlobal B r := by
  have eq (s) (hs : MeasurableSet[B.val.label 1] s) :
      a.row B 1 i ⁻¹' s = a.row B 1 r ⁻¹' s :=
    B.property.synchronize _ _ h s hs
  apply le_antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs,(eq _ hs).symm⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs,eq _ hs⟩

theorem globals_le (r : D.support) : a.globals B r ≤ (B.val.base.L 2).m :=
  sup_le (Field.sub B.val _) ((MeasurableSpace.comap_mono (B.val.sub 1)).trans
    (B.val.base.preserve (a.first 1 r)).measurable.comap_le)

theorem gamma_given_col (i j : D.support) (sat : Rich D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) :
    Stable (B.val.base.L 2).μ (a.rowGlobal B i) (colFull B 0 j)
      ((B.val.label 0).comap (a.meet B 0 i j)) := by
  have hp := B.val.base.preserve (a.first 1 i)
  have hm := (B.val.base.preserve (D.last 0 j)).measurable.comap_le
  have hb := (MeasurableSpace.comap_mono (B.val.sub 0)).trans hm
  have law := ProductLaw.pull (B := B.val.base.L 1) hp
    (B.val.sub 1) (fun _ : Unit => hm) (fun _ => hb)
    (B.property.face (D.last 0 j))
  have ht := plane_stable law (fun _ =>
    (MeasurableSpace.comap_mono hb).trans hp.measurable.comap_le) ()
  have h : Stable (B.val.base.L 2).μ (a.meetFull B 0 i j)
      (a.rowGlobal B i) ((B.val.label 0).comap (a.meet B 0 i j)) := by
    rw [meetFull,a.meet_eq,← MeasurableSpace.comap_comp,← MeasurableSpace.comap_comp]
    exact ht
  have le : (B.val.label 0).comap (a.meet B 0 i j) ≤ a.rowGlobal B i := by
    rw [a.meet_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (B.property.restrictLabel (D.last 0 j))
  have uv : (B.val.label 0).comap (a.meet B 0 i j) ≤ a.meetFull B 0 i j :=
    MeasurableSpace.comap_mono (B.val.sub 0)
  have gm := (MeasurableSpace.comap_mono (B.val.sub 1)).trans hp.measurable.comap_le
  have mm : a.meetFull B 0 i j ≤ (B.val.base.L 2).m :=
    ((B.val.base.preserve (a.first 0 i)).measurable.comp
      (B.val.base.preserve (D.last 1 j)).measurable).comap_le
  have h' := h.reverse gm mm le le_rfl
  rw [sup_eq_right.mpr uv] at h'
  exact fun s hs => (a.shared_cell B 0 i j sat closed ok s
    (MeasurableSpace.comap_mono (B.val.sub 1) _ hs)).trans (h' s hs)

theorem face_at_globals {Ω : Type} {C T : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → (B.val.base.L 1).X} (hp : MeasurePreserving f μ (B.val.base.L 1).μ)
    (hc : C ≤ m) (ht : T ≤ (B.val.label 1).comap f)
    (h : Stable μ C ((B.val.base.L 1).m.comap f) T) :
    ∀ᵐ w ∂μ, MeasurePreserving f (condExpKernel μ ((B.val.label 1).comap f ⊔ C) w)
      (condExpKernel (B.val.base.L 1).μ (B.val.label 1) (f w)) := by
  have hl := B.val.sub 1
  have gh := MeasurableSpace.comap_mono (g := f) hl
  apply kernel_of_regression (sup_le (gh.trans hp.measurable.comap_le) hc) hl hp
  intro g mg bg
  obtain ⟨b,hb⟩ := bg
  have hi : Integrable g (B.val.base.L 1).μ :=
    (integrable_const b).mono' mg.aestronglyMeasurable (ae_of_all _ hb)
  have hf := mg.comp_measurable (comap_measurable f)
  exact (missing_step hp.measurable.comap_le hc gh ht h hf
    ((integrable_const b).mono' (mg.comp_measurable hp.measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _))).trans (transfer_ce (B := B.val.base.L 1) hp hl hi)

theorem row_marginal (r i : D.support) (sat : Rich D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (same : D.sameLabel (a.first 1 i) (a.first 1 r)) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, MeasurePreserving (a.row B 1 i)
      (condExpKernel (B.val.base.L 2).μ (a.globals B r) w)
      (condExpKernel (B.val.base.L 1).μ (B.val.label 1) (a.row B 1 r w)) := by
  have le : (B.val.label 0).comap (a.meet B 0 i r) ≤ a.rowGlobal B i := by
    rw [a.meet_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (B.property.restrictLabel (D.last 0 r))
  have h := face_at_globals B (B.val.base.preserve (a.first 1 i))
    (Field.sub B.val (D.earlier 1)) le
    (a.beta_given_row B 0 i r sat closed ok)
  rw [globals,← a.rowGlobal_eq B i r same,sup_comm]
  filter_upwards [h] with w hw
  exact ⟨hw.measurable,hw.map_eq.trans (level_agrees B _ _ same w)⟩

theorem col_marginal (r j : D.support) (sat : Rich D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ r) (same : D.sameLabel (D.last 1 j) (D.last 1 r)) :
    ∀ᵐ w ∂(B.val.base.L 2).μ, MeasurePreserving (diagColumn B j)
      (condExpKernel (B.val.base.L 2).μ (a.globals B r) w)
      (condExpKernel (B.val.base.L 1).μ (B.val.label 1) (diagColumn B r w)) := by
  have le := a.base_le_beta B 0 r j
  rw [beta_eq B 0 j] at le
  have sub : a.rowGlobal B r ≤ (B.val.base.L 2).m :=
    (MeasurableSpace.comap_mono (B.val.sub 1)).trans
      (B.val.base.preserve (a.first 1 r)).measurable.comap_le
  have h := face_at_globals B (B.val.base.preserve (D.last 1 j))
    sub le (a.gamma_given_col B r j sat closed ok)
  rw [globals,commonLabel,beta_eq B 0 j]
  filter_upwards [h] with w hw
  exact ⟨hw.measurable,hw.map_eq.trans (level_agrees B _ _ same w)⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
