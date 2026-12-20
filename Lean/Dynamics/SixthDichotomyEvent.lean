import Dynamics.SixthDichotomy
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # A Borel test for appearance up to phase on a fixed cell -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

theorem measurableSet_lineEq {Q K : Type} [MeasurableSpace Q] [MeasurableSpace K]
    {ν : Measure K} [IsProbabilityMeasure ν] {f : K → ℂ} {g : Q → K → ℂ}
    (mf : Measurable f) (uf : ∀ x, ‖f x‖ = 1) (mg : Measurable (Function.uncurry g)) :
    MeasurableSet {q | LineEq ν f (g q)} := by
  let z := fun q => ∫ x, ⟪f x,g q x⟫_ℂ ∂ν
  have mz : Measurable z := ((mf.comp measurable_snd).inner mg).stronglyMeasurable.integral_prod_right'.measurable
  let s := {p : Q × K | g p.1 p.2 = z p.1 * f p.2}
  have ms : MeasurableSet s :=
    measurableSet_eq_fun mg ((mz.comp measurable_fst).mul (mf.comp measurable_snd))
  have eq : {q | LineEq ν f (g q)} =
      {q | ‖z q‖ = 1} ∩ {q | ν (Prod.mk q ⁻¹' sᶜ) = 0} := by
    ext q
    constructor
    · intro h
      obtain ⟨c,hc,ec⟩ := LineEq.symm h
      have ez : z q = c := by
        trans ∫ _ : K, c ∂ν
        · apply integral_congr_ae
          filter_upwards [ec] with x hx
          rw [hx,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,uf]
          norm_num
        · simp
      refine ⟨(congrArg norm ez).trans hc,?_⟩
      change ∀ᵐ x ∂ν, g q x = z q * f x
      rw [ez]
      exact ec
    · rintro ⟨hz,he⟩
      exact LineEq.symm ⟨z q,hz,he⟩
  rw [eq]
  exact (measurableSet_eq_fun mz.norm measurable_const).inter
    ((measurable_measure_prodMk_left (ν := ν) ms.compl) (measurableSet_singleton 0))
end Dynamics.JointRotation.Join
