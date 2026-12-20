import Dynamics.JoinConditional

/-! Real-valued form of saturation for the roll argument. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation

private theorem conditional_cast {B : Level} {g : B.X → ℝ} (hg : MemLp g 2 B.μ) :
    (fun x => ((B.μ[g|B.H]) x : ℂ)) =ᵐ[B.μ] B.μ[(fun x => (g x : ℂ))|B.H] := by
  have ig := hg.integrable (by norm_num)
  have ic : Integrable (fun x => ((B.μ[g|B.H]) x : ℂ)) B.μ := integrable_condExp.ofReal
  refine ae_eq_condExp_of_forall_setIntegral_eq B.sub ig.ofReal (fun _ _ _ => ic.integrableOn)
    (fun s hs _ => ?_) (Complex.continuous_ofReal.comp_stronglyMeasurable
      stronglyMeasurable_condExp).aestronglyMeasurable
  rw [integral_complex_ofReal, integral_complex_ofReal, setIntegral_condExp B.sub ig hs]

universe u v
namespace Family
variable {D : Family.{u,v}}

theorem Saturated.real {b : D.Obj} (h : D.Saturated b) {c : D.Obj}
    (f : D.Arrow b c) (k : ℕ) {g : (D.level b k).X → ℝ}
    (hg : MemLp g 2 (D.level b k).μ) :
    let B := D.level b k
    let C := D.level c k
    let π := (D.link f k).map
    C.μ[g ∘ π | C.H] =ᵐ[C.μ] (B.μ[g | B.H]) ∘ π := by
  intro B C π
  let e := D.link f k
  have left := conditional_cast (B := C) (hg.comp_measurePreserving e.preserve)
  have mid := h.conditional f k (hg.ofReal (K := ℂ))
  have right := e.preserve.quasiMeasurePreserving.ae_eq (conditional_cast (B := B) hg)
  filter_upwards [left, mid, right] with x hx hy hz
  exact Complex.ofReal_injective (hx.trans (hy.trans hz.symm))

end Family
end Dynamics.JointRotation.Join.Saturation
