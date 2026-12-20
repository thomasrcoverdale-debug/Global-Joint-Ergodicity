import Dynamics.FifthKernelDistal
import Dynamics.FifthSaturationEnd

/-! # Conditional marginals of a single equivariant coordinate

Agreement over the trivial field for a singleton family is automatic.
Promoting it along the maximal tower gives regression to the original
distal field. Countably many indicator tests then identify the whole
conditional measure on one conull set. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
set_option maxHeartbeats 850000
variable {Ω Y : Type} {H : MeasurableSpace Ω} {Q : MeasurableSpace Y} [m : MeasurableSpace Ω] [r : MeasurableSpace Y]
    [StandardBorelSpace Ω] [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Ω → Y} {T : Equiv.Perm Ω} {S : Equiv.Perm Y}

theorem distal_factor_regression (ht : Pres μ T) (hs : Pres ν S)
    (hp : MeasurePreserving p μ ν) (eq : Function.Semiconj p T S)
    (f : Y → ℝ) (hm : StronglyMeasurable f) (hb : ∃ b : ℝ, ∀ y, ‖f y‖ ≤ b) :
    μ[f ∘ p | distalField μ T] =ᵐ[μ] (ν[f | distalField ν S]) ∘ p := by
  let R := r.comap p
  let Q := (distalField ν S).comap p
  letI : MeasurableSpace Ω := m
  have hr : R ≤ m := hp.measurable.comap_le
  have hd := distalField_le ν S
  have qr : Q ≤ R := MeasurableSpace.comap_mono hd
  have qh := distalField_comap_le (T := T) hp hs eq
  have mp (n : ℕ) : MeasurePreserving (T^[n]) μ μ := by
    simpa only [zpow_natCast,Equiv.Perm.coe_pow] using ht (n:ℤ)
  have ms (n : ℕ) : MeasurePreserving (S^[n]) ν ν := by
    simpa only [zpow_natCast,Equiv.Perm.coe_pow] using hs (n:ℤ)
  have stable (n : ℕ) : Measurable[R,R] (T^[n]) := by
    rw [measurable_iff_comap_le]
    unfold R
    rw [MeasurableSpace.comap_comp,(eq.iterate_right n).comp_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ms n).measurable.comap_le
  have base : Agreement μ ⊥ (fun _ : Unit => R) (fun _ => Q) := by
    intro F _ _
    simpa using (condExp_condExp_of_le (bot_le : ⊥ ≤ Q) (qr.trans hr) (μ := μ)
      (f := F ())).symm
  have mix := (weak_distalField hs).pull (T := fun n => T^[n]) hd hp ms
    (fun n => (eq.iterate_right n).comp_eq)
  have law := base.promote mp (fun _ => hr) (fun _ => qr) (fun _ => qh)
    (fun _ => stable) (fun _ => mix) bot_le (canonical_tower ht)
  have first := Ordered.one_test law (fun _ => qr.trans hr) () (f ∘ p)
    (hm.comp_measurable (Measurable.of_comap_le le_rfl)) (hb.imp fun _ h x => h _)
  let D : Level := {X := Y, μ := ν, H := distalField ν S, sub := hd}
  obtain ⟨b,hb⟩ := hb
  exact first.trans (transfer_ce (B := D) hp hd
    ((integrable_const b).mono' hm.aestronglyMeasurable (ae_of_all _ hb)))

theorem kernel_of_regression
    (hh : H ≤ m) (hq : Q ≤ r) (hp : MeasurePreserving p μ ν)
    (reg : ∀ f : Y → ℝ, StronglyMeasurable f → (∃ b : ℝ, ∀ y, ‖f y‖ ≤ b) →
      μ[f ∘ p | H] =ᵐ[μ] (ν[f|Q]) ∘ p) :
    ∀ᵐ x ∂μ, MeasurePreserving p (condExpKernel μ H x) (condExpKernel ν Q (p x)) := by
  have test (s : Set Y) (hs : MeasurableSet s) :
      ∀ᵐ x ∂μ, (condExpKernel μ H x).map p s = condExpKernel ν Q (p x) s := by
    let g := s.indicator (1 : Y → ℝ)
    have eg : g ∘ p = (p ⁻¹' s).indicator (1 : Ω → ℝ) := by
      ext x
      by_cases hx : p x ∈ s <;> simp [g,hx]
    have eq := reg g (stronglyMeasurable_const.indicator hs)
      ⟨1,fun x => (norm_indicator_le_norm_self (fun _ => (1:ℝ)) x).trans norm_one.le⟩
    rw [eg] at eq
    filter_upwards [condExpKernel_ae_eq_condExp (μ := μ) hh (hp.measurable hs),eq,
      hp.quasiMeasurePreserving.ae (condExpKernel_ae_eq_condExp (μ := ν) hq hs)] with x h e k
    rw [Measure.map_apply hp.measurable hs]
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h.trans (e.trans k.symm))
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = r :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (s : C) : MeasurableSet s.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom s.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  filter_upwards [ae_all_iff.mpr (fun s : C => test _ (measurable s))] with x hx
  exact ⟨hp.measurable,Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    gen.symm piC (Set.iUnion_const _) (fun _ => alg.univ_mem) (fun _ => measure_ne_top _ _)
    (fun s hs => hx ⟨s,hs⟩)⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
