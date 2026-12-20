import Dynamics.EightAE
import Dynamics.JAInvariant

/-! # Invariant sigma fields after changing a map on a null set
The two exact sigma fields may differ. Their completed invariant events
and their conditional expectations agree modulo null sets. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1600
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {P : Equiv.Perm X}
  {T : X → X} {g : X → ℂ}

theorem pres_of_maps (ht : MeasurePreserving P μ μ) (hi : Measurable ⇑P⁻¹) : Pres μ P := by
  let e : X ≃ᵐ X := ⟨P,ht.measurable,hi⟩
  intro n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact ht.iterate n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,Equiv.Perm.coe_pow]
    exact (MeasurePreserving.symm e ht).iterate _

theorem mod_invariant_set (ht : MeasurePreserving T μ μ) {s : Set X} :
    (NullMeasurableSet s μ ∧ T ⁻¹' s =ᵐ[μ] s) ↔
      ∃ t, MeasurableSet[invariants T] t ∧ t =ᵐ[μ] s := by
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨t,hm,eq,hi⟩ := ht.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hs he
    exact ⟨t,measurableSet_invariants.mpr ⟨hm,hi⟩,eq⟩
  · rintro ⟨t,hm,eq⟩
    obtain ⟨m,h⟩ := measurableSet_invariants.mp hm
    exact ⟨m.nullMeasurableSet.congr eq,(ht.quasiMeasurePreserving.preimage_ae_eq eq.symm).trans
      ((EventuallyEq.of_eq h).trans eq)⟩

theorem invariant_of_ae_eq (hp : Pres μ P) (he : T =ᵐ[μ] P)
    (hg : Measurable[invariants T] g) : AEStronglyMeasurable[invariants P] g μ := by
  obtain ⟨hm,hi⟩ := measurable_invariants_dom.mp hg
  obtain ⟨t,ht,mt,nt⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let D : Set X := {x | ∀ m : ℤ, (P^m) x ∈ tᶜ}
  have md : MeasurableSet D := by
    rw [show D = ⋂ m : ℤ, (P^m) ⁻¹' tᶜ by ext; simp [D]]
    exact MeasurableSet.iInter fun m => mt.compl.preimage (hp m).measurable
  have hd : ∀ᵐ x ∂μ, x ∈ D := by
    have h : ∀ᵐ x ∂μ, x ∈ tᶜ := by simpa [ae_iff] using nt
    exact ae_all_iff.mpr fun m => (hp m).quasiMeasurePreserving.ae h
  have step (m : ℤ) (x : X) : (P^m) (P x) = (P^(m+1)) x := by
    rw [zpow_add,zpow_one]; rfl
  have stable (x : X) : P x ∈ D ↔ x ∈ D := by
    constructor
    · intro h m
      have e := h (m-1)
      rwa [step,sub_add_cancel] at e
    · intro h m
      rw [step]; exact h _
  have eq : (D.indicator g) ∘ P = D.indicator g := by
    funext x
    by_cases hx : x ∈ D
    · have e : T x = P x := by
        by_contra hh
        exact hx 0 (by simpa using ht hh)
      rw [Function.comp_apply,Set.indicator_of_mem ((stable x).mpr hx),Set.indicator_of_mem hx,← e]
      have q : x ∈ (g ∘ T) ⁻¹' {g x} := by rw [hi _ (measurableSet_singleton _)]; rfl
      exact q
    · simp [Set.indicator,hx,stable]
  have hh : Measurable[invariants P] (D.indicator g) :=
    measurable_invariants_dom.mpr ⟨hm.indicator md,fun _ _ => by rw [eq]⟩
  exact ⟨_,hh.stronglyMeasurable,hd.mono fun _ hx => (Set.indicator_of_mem hx g).symm⟩

theorem projection_ae_eq [IsProbabilityMeasure μ] (ht : MeasurePreserving T μ μ)
    (hp : Pres μ P) (he : T =ᵐ[μ] P) (f : X → ℂ) :
    μ[f|invariants T] =ᵐ[μ] μ[f|invariants P] := by
  by_cases hf : Integrable f μ
  · refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le P) hf
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      (invariant_of_ae_eq hp he stronglyMeasurable_condExp.measurable)
    intro s hs _
    obtain ⟨m,e⟩ := measurableSet_invariants.mp hs
    have h : T ⁻¹' s =ᵐ[μ] s :=
      (show T ⁻¹' s =ᵐ[μ] P ⁻¹' s from he.mono fun _ hx => congrArg s hx).trans (EventuallyEq.of_eq e)
    obtain ⟨t,hm,eq⟩ := (mod_invariant_set ht).mp ⟨m.nullMeasurableSet,h⟩
    rw [← Measure.restrict_congr_set eq]
    exact setIntegral_condExp (invariants_le T) hf hm
  · simp only [condExp_of_not_integrable hf]
    exact EventuallyEq.rfl
end Dynamics.JointRotation.Sequences
