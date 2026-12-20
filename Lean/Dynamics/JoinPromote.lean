import Dynamics.JoinReal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Transfer (10) onto a common realization of a regrouped roll. -/
open MeasureTheory Filter
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation
variable {Ω : Type} [m : MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

theorem realize {B : Level} {r : Ω → B.X} (hr : MeasurePreserving r ν B.μ)
    {g : B.X → ℝ} (hg : Integrable g B.μ) :
    ν[g ∘ r | B.H.comap r] =ᵐ[ν] (B.μ[g | B.H]) ∘ r := by
  have h : B.H.comap r ≤ m := by
    rintro _ ⟨s,hs,rfl⟩
    exact hr.measurable (B.sub s hs)
  have e : Measurable[B.H.comap r,B.H] r := fun s hs => ⟨s,hs,rfl⟩
  have hi (u : B.X → ℝ) (hu : Integrable u B.μ) : Integrable (u ∘ r) ν :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hu).comp_measurePreserving hr)
  refine (ae_eq_condExp_of_forall_setIntegral_eq h (hi g hg)
    (fun _ _ _ => (hi _ (show Integrable (B.μ[g|B.H]) B.μ from integrable_condExp)).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable e).aestronglyMeasurable).symm
  rintro _ ⟨s,hs,rfl⟩ _
  have tr (f : B.X → ℝ) (hf : Integrable f B.μ) :
      (∫ x in r ⁻¹' s, (f ∘ r) x ∂ν) = ∫ x in s, f x ∂B.μ := by
    have t := setIntegral_map (B.sub s hs) (show AEStronglyMeasurable f (ν.map r) by
      rw [hr.map_eq]; exact hf.aestronglyMeasurable) hr.measurable.aemeasurable
    rw [hr.map_eq] at t
    exact t.symm
  rw [tr (B.μ[g|B.H]) integrable_condExp, tr g hg, setIntegral_condExp B.sub hg hs]

universe u v
namespace Family
variable {D : Family.{u,v}}

theorem Saturated.promote {b : D.Obj} (h : D.Saturated b) {c : D.Obj}
    (f : D.Arrow b c) (k : ℕ) {g : (D.level b k).X → ℝ}
    (hg : MemLp g 2 (D.level b k).μ) {r : Ω → (D.level c k).X}
    (hr : MeasurePreserving r ν (D.level c k).μ) :
    let B := D.level b k
    let C := D.level c k
    let π := (D.link f k).map
    ν[g ∘ π ∘ r | C.H.comap r] =ᵐ[ν] (B.μ[g | B.H]) ∘ π ∘ r := by
  intro B C π
  exact (realize (B := C) hr ((hg.comp_measurePreserving (D.link f k).preserve).integrable
    (by norm_num))).trans (hr.quasiMeasurePreserving.ae_eq (h.real f k hg))

end Family
end Dynamics.JointRotation.Join.Saturation
