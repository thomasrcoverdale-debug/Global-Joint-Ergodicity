import Dynamics.SixthUngroup
import Dynamics.FifthTransportSquare

/-! # Testing two individual partners against all remaining entries -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 1000000
variable {Ω I K : Type} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace K]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Measure (I → K)}
    {p : Ω → I → K} {x y : Ω → K} {j : I} {l : Others j} {χ : I → K → ℂ}

theorem ExactProduct.partner_weight (hχ : ExactProduct ρ χ)
    (hp : MeasurePreserving p ν ρ)
    (ex : ∀ w, x w = p w j) (ey : ∀ w, y w = p w l.val)
    {u : Lp ℂ 2 (ν.map x)} {v : Lp ℂ 2 (ν.map y)}
    (eu : ⇑u =ᵐ[ν.map x] fun k => conj (χ j k)) (ev : ⇑v =ᵐ[ν.map y] χ l.val) :
    ∃ f : (Others l → K) → ℂ, Measurable f ∧ (∀ w, ‖f w‖ = 1) ∧
      (∫ w, f ((others l ∘ others j ∘ p) w) * ⟪u (x w),v (y w)⟫_ℂ ∂ν) ≠ 0 := by
  obtain ⟨mχ,uχ,z,hz,eq⟩ := hχ
  let f := fun q : Others l → K => ∏ a : Others l, χ a.val.val (q a)
  refine ⟨f,univ.measurable_prod fun a _ => (mχ _).comp (measurable_pi_apply _),
    fun q => by simp [f,norm_prod,uχ],?_⟩
  have mx : MeasurePreserving x ν (ν.map x) :=
    ⟨by rw [funext ex]; exact (measurable_pi_apply _).comp hp.measurable,rfl⟩
  have my : MeasurePreserving y ν (ν.map y) :=
    ⟨by rw [funext ey]; exact (measurable_pi_apply _).comp hp.measurable,rfl⟩
  have split {J : Type} [Fintype J] (r : J → ℂ) (b : J) :
      ∏ a, r a = r b * ∏ a : Others b, r a.val := by
    rw [← mul_prod_erase univ r (mem_univ b),prod_subtype (p := fun a => a ≠ b) _ (by simp)]
  have aux : (∫ w, f ((others l ∘ others j ∘ p) w) * ⟪u (x w),v (y w)⟫_ℂ ∂ν) =
      ∫ _ : Ω, z ∂ν := by
    apply integral_congr_ae
    filter_upwards [mx.quasiMeasurePreserving.ae_eq eu,my.quasiMeasurePreserving.ae_eq ev,
      hp.quasiMeasurePreserving.ae eq] with w hw h'w eqw
    simp only [Function.comp_apply] at hw h'w
    rw [hw,h'w,RCLike.inner_apply,starRingEnd_self_apply,ex,ey,← eqw,
      split _ j,split (fun a : Others j => χ a.val (p w a.val)) l]
    simp only [f,Function.comp_apply,others]
    rw [mul_comm,mul_comm (χ l.val (p w l.val)),mul_assoc]
    congr 4
    exact Subsingleton.elim _ _
  rw [aux]
  have nz : z ≠ 0 := fun e => by simp [e] at hz
  simpa using nz

end Dynamics.JointRotation.Join
