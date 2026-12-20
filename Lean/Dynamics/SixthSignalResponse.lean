import Dynamics.SixthSignalClosure
import Dynamics.SixthTransportNames

/-! # Fibre response after choosing the local names -/
open Filter TopologicalSpace MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.SignalTest
open Plane Plane.Shared
set_option synthInstance.maxSize 1300
set_option maxHeartbeats 1200000
variable {I J B Q U K Y : Type} [Fintype I] [MeasurableSpace Y]
    {ρ : Measure (I → Y)} {m : Measure Y} {i : I}
    [MeasurableSpace U] {κ : Kernel U Y}
    [MeasurableSpace K] [MeasurableSpace Q] {ξ : Kernel Q (I → Y)}
    [IsMarkovKernel ξ] {e : I → Q → U} {x : Y → K}
    {χ : I → J → Y → ℂ} {P : J → Set B} {b : B}
    {π : B → Measure Q}

theorem response (hx : Measurable x)
    (all : ∀ i, ∀ᵐ q ∂π b, FullRegression (ξ q) (κ (e i q)) i)
    (names : Profiles.NamedAt κ ξ e π P χ b) :
    FibreResponse (π b) ξ e κ x χ P b := by
  intro i F hF
  let H (y : I → Y) := conj (∏ j ∈ univ.erase i, F j (x (y j)))
  have hH : BM H := by
    choose C hc hb using fun j => (hF j).2
    refine ⟨Complex.conjCLE.continuous.measurable.comp ((univ.erase i).measurable_prod
      fun j _ => (hF j).1.comp (hx.comp (measurable_pi_apply j))), ∏ j ∈ univ.erase i, C j,
      prod_nonneg (fun j _ => hc j),fun y => ?_⟩
    unfold H
    rw [RCLike.norm_conj,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  have ind (y z : I → Y) (eq : ∀ j, j ≠ i → y j = z j) : H y = H z := by
    apply congrArg (conj : ℂ → ℂ)
    exact prod_congr rfl fun j hj => by rw [eq j (mem_erase.mp hj).1]
  filter_upwards [all i,names i] with q hq hn
  intro v hv zero
  obtain ⟨h,full⟩ := hq
  let w := (bounded_memLp_two (ρ := ξ q) hH).toLp H
  have ew : ⇑w =ᵐ[ξ q] H := (bounded_memLp_two (ρ := ξ q) hH).coeFn_toLp
  let r := ((pull h)†) w
  have hr : r ∈ lineSpan (slotExact (ξ q) (κ (e i q)) i) := full w H hH ew ind
  let z := hv.toLp v
  have hz : z ∈ (Submodule.span ℂ (slotExact (ξ q) (κ (e i q)) i))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro l hl
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨j,hj,c,hc⟩ := hn l hl
      rw [L2.inner_def]
      trans ∫ y, conj c * ⟪χ i j y,v y⟫_ℂ ∂κ (e i q)
      · apply integral_congr_ae
        filter_upwards [hc,hv.coeFn_toLp] with y hy hy'
        change ⟪l y,z y⟫_ℂ = _
        rw [hy,show z y = v y from hy',← smul_eq_mul,inner_smul_left]
      rw [integral_const_mul,show (∫ y, ⟪χ i j y,v y⟫_ℂ ∂κ (e i q)) = 0 from zero j hj,mul_zero]
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul _ _ _ he => rw [inner_smul_left,he,mul_zero]
  have e0 : ⟪r,z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hr z hz)
  refine Eq.trans ?_ e0
  unfold r
  rw [adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  have ez : ⇑(pull h z) =ᵐ[ξ q] fun y : I → Y => v (y i) :=
    (hv.comp_measurePreserving h).coeFn_toLp
  filter_upwards [ew,ez] with y e₁ e₂
  simp only [e₁,e₂,H,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

end Dynamics.JointRotation.Join.SignalTest
