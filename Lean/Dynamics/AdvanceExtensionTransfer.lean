import Dynamics.AdvanceExtensionLaw
import Dynamics.JoinPromote
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Pullback of (9) along a measure-preserving realization. A test on a
pulled-back plane field factors through the original plane, even when
the realization map is not pointwise surjective. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

variable {Ω I : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {B : Level} {r : Ω → B.X} [Fintype I]

theorem transfer_ce (hr : MeasurePreserving r μ B.μ) {H : MeasurableSpace B.X}
    (h : H ≤ B.m) {g : B.X → ℝ} (hg : Integrable g B.μ) :
    μ[g ∘ r | H.comap r] =ᵐ[μ] (B.μ[g|H]) ∘ r :=
  realize (B := {B with H := H, sub := h}) hr hg

theorem ProductLaw.pull (hr : MeasurePreserving r μ B.μ)
    {P : MeasurableSpace B.X} {R Q : I → MeasurableSpace B.X}
    (hp : P ≤ B.m) (hrm : ∀ i, R i ≤ B.m) (hqm : ∀ i, Q i ≤ B.m)
    (law : ProductLaw B.μ P R Q) :
    ProductLaw μ (P.comap r) (fun i => (R i).comap r) (fun i => (Q i).comap r) := by
  intro F hm hb
  letI : MeasurableSpace B.X := B.m
  choose G hg he using fun i => StronglyMeasurable.exists_eq_measurable_comp (mY := R i) (f := r) (hm i)
  choose C hc using hb
  have gm (i) := (hg i).mono (hrm i)
  have gb (i) : ∀ᵐ x ∂B.μ, ‖G i x‖ ≤ C i := by
    have ms : MeasurableSet {x | ‖G i x‖ ≤ C i} :=
      measurableSet_le (gm i).measurable.norm measurable_const
    rw [← hr.map_eq,ae_map_iff hr.measurable.aemeasurable ms]
    have h := hc i
    rw [he i] at h
    exact h
  have gi (i) : Integrable (G i) B.μ :=
    (integrable_const (C i)).mono' (gm i).aestronglyMeasurable (gb i)
  have gp : Integrable (∏ i, G i) B.μ := by
    refine (integrable_const (∏ i, C i)).mono'
      (Finset.stronglyMeasurable_prod' _ (fun i _ => gm i)).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr gb] with x hx
    rw [Finset.prod_apply,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)
  have ep : (∏ i, F i) = (∏ i, G i) ∘ r := by
    funext x
    simp only [Function.comp_apply,Finset.prod_apply,he]
  rw [ep]
  refine (transfer_ce (B := B) hr hp gp).trans
    ((hr.quasiMeasurePreserving.ae_eq (law G hg (fun i => ⟨C i,gb i⟩))).trans ?_)
  have eq : ∀ᵐ x ∂μ, ∀ i, (μ[F i|(Q i).comap r]) x = (B.μ[G i|Q i]) (r x) := by
    apply ae_all_iff.mpr
    intro i
    rw [he i]
    exact transfer_ce (B := B) hr (hqm i) (gi i)
  filter_upwards [eq] with x hx
  simp only [Finset.prod_apply,Function.comp_apply,hx]

/-- A prescribed regression on fixed coordinates survives increasing
conditioning fields. The coordinates need not be measurable in any of them. -/
theorem regression_limit (P : Filtration ℕ m) (F K : Ω → ℝ)
    (h : ∀ n, μ[F|P n] =ᵐ[μ] K) : μ[F|⨆ n, P n] =ᵐ[μ] K := by
  have all : ∀ᵐ x ∂μ, ∀ n, (μ[F|P n]) x = K x := ae_all_iff.mpr h
  filter_upwards [all,tendsto_ae_condExp (ℱ := P) (μ := μ) F] with x hx ht
  exact tendsto_nhds_unique (ht.congr hx) tendsto_const_nhds

end Dynamics.JointRotation.Join.Saturation.Inverse
