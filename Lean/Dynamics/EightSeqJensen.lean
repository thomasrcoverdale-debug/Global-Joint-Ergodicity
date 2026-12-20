import Dynamics.EightSeqReduction

/-! # The projected zero-shift bound in the common-factor case
Here the projections agree, so ordinary power Jensen suffices. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Recurrence
open Diagonal Convergence
set_option maxHeartbeats 1500000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ι → Equiv.Perm X} {A : Set X}

def ind (A : Set X) : X → ℂ := A.indicator fun _ => 1

omit [MeasurableSpace X] in
theorem ind_le (A : Set X) (x : X) : ‖ind A x‖ ≤ 1 := by
  by_cases h : x ∈ A <;> simp [ind,h]

omit [Fintype ι] in
theorem ind_proj (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (ha : MeasurableSet A) :
    project μ U (ind A) =ᵐ[μ]
      fun x => (↑(μ[A.indicator (fun _ => (1:ℝ))|eigenField μ U] x) : ℂ) := by
  have hk := eigenField_le μ U
  let a := A.indicator (fun _ => (1:ℝ))
  have ia : Integrable a μ := (integrable_const _).indicator ha
  have ib : Integrable (ind A) μ := (integrable_const _).indicator ha
  have ic : Integrable (fun x => (↑(μ[a|eigenField μ U] x):ℂ)) μ := integrable_condExp.ofReal
  refine (project_ae U (measurable_const.indicator ha) (ind_le A)).trans ?_
  refine (ae_eq_condExp_of_forall_setIntegral_eq hk ib (fun _ _ _ => ic.integrableOn)
    ?_ (Complex.continuous_ofReal.comp_stronglyMeasurable
      stronglyMeasurable_condExp).aestronglyMeasurable).symm
  intro s hs _
  rw [integral_complex_ofReal,setIntegral_condExp hk ia hs,← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ A <;> simp [a,ind,h])

theorem projected_lower (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (ha : MeasurableSet A) :
    μ.real A ^ (Fintype.card ι + 1) ≤
      (corr μ U (ind A) (fun _ => project μ U (ind A)) 0).re := by
  have hk := eigenField_le μ U
  let a := A.indicator (fun _ => (1:ℝ))
  let p := μ[a|eigenField μ U]
  let s := Fintype.card ι
  let q := fun x => p x ^ s
  have ia : Integrable a μ := (integrable_const _).indicator ha
  have pn : ∀ᵐ x ∂μ, 0 ≤ p x :=
    condExp_nonneg (ae_of_all _ fun x => by by_cases h : x ∈ A <;> simp [a,h])
  have ip : Integrable p μ := integrable_condExp
  have mq : StronglyMeasurable[eigenField μ U] q :=
    (continuous_pow s).comp_stronglyMeasurable stronglyMeasurable_condExp
  have bq : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1 := by
    filter_upwards [ind_proj μ U ha] with x hx
    have hp : ‖p x‖ ≤ 1 := by
      have b := project_bound μ U (ind A) x
      rw [hx,Complex.norm_real] at b
      exact b
    rw [show q x = p x ^ s from rfl,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hp
  have pull : μ[q * a|eigenField μ U] =ᵐ[μ] q * p :=
    condExp_stronglyMeasurable_mul_of_bound hk mq ia 1 bq
  have ints : Integrable (fun x => p x ^ (s + 1)) μ := by
    simp only [pow_succ]
    exact integrable_condExp.congr pull
  have lower := (convexOn_pow (s+1)).map_integral_le (continuous_pow _).continuousOn
    isClosed_Ici pn ip ints
  have mean : (∫ x, p x ∂μ) = μ.real A := by
    rw [show (∫ x, p x ∂μ) = ∫ x, a x ∂μ from integral_condExp hk]
    simp [a,integral_indicator ha]
  have ident : corr μ U (ind A) (fun _ => project μ U (ind A)) 0 =
      ((∫ x, p x ^ (s+1) ∂μ : ℝ) : ℂ) := by
    have eq : (∫ x, p x ^ (s+1) ∂μ) = ∫ x, (q * a) x ∂μ := by
      rw [← integral_condExp hk (f := q * a),integral_congr_ae pull]
      simp only [q,Pi.mul_apply,pow_succ]
    rw [eq,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ind_proj μ U ha] with x hx
    change project μ U (ind A) x = (p x : ℂ) at hx
    simp only [tensor,Pi.zero_apply,zpow_zero,Equiv.Perm.one_apply,hx,prod_const,card_univ,
      Pi.mul_apply,q,s,Complex.ofReal_mul,Complex.ofReal_pow]
    by_cases h : x ∈ A <;> simp [a,ind,h]
  rw [ident,Complex.ofReal_re]
  rw [mean] at lower
  exact lower

/-- Pullback convention for the joint return event. -/
def intersection (U : ι → Equiv.Perm X) (A : Set X) (m : Times ι) :=
  A ∩ ⋂ i, (U i ^ m i) ⁻¹' A

omit [IsProbabilityMeasure μ] in
theorem corr_indicator (hu : ∀ i, Pres μ (U i)) (ha : MeasurableSet A) (m : Times ι) :
    corr μ U (ind A) (fun _ => ind A) m = (μ.real (intersection U A m) : ℂ) := by
  have hm : MeasurableSet (intersection U A m) :=
    ha.inter (MeasurableSet.iInter fun i => ha.preimage (hu i (m i)).measurable)
  have eq : (fun x => ind A x * tensor U (fun _ => ind A) m x) = ind (intersection U A m) := by
    funext x
    by_cases hx : x ∈ A
    · by_cases h : ∀ i, (U i ^ m i) x ∈ A
      · simp [tensor,ind,intersection,hx,h]
      · obtain ⟨i,hi⟩ := not_forall.mp h
        have z : tensor U (fun _ => ind A) m x = 0 :=
          prod_eq_zero (mem_univ i) (by simp [ind,hi])
        have hm' : x ∉ intersection U A m := fun hx' => hi (Set.mem_iInter.mp hx'.2 i)
        rw [z,mul_zero]
        simp [ind,hm']
    · have hm' : x ∉ intersection U A m := fun h => hx h.1
      simp [ind,hx,hm']
  unfold corr
  rw [eq]
  simp [ind,integral_indicator hm]

end Dynamics.JointRotation.Recurrence
