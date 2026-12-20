import Dynamics.FourthDictionary

/-!
# A nonconstant exact product at a marked slot

It suffices to span the active space at a single slot. If every exact
product were constant there, its generators would all be orthogonal
to the centered input, hence so would the regression of the other
inputs. This contradicts the nonzero conditional tensor.
-/
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000

variable {I K : Type} [Fintype I] [MeasurableSpace K]
    {ρ : Measure (I → K)} [IsProbabilityMeasure ρ] {η : Measure K} [IsProbabilityMeasure η]
    {f : I → K → ℂ}

/-- A pointwise criterion for the tensor to vanish. -/
theorem tensor_zero_of_constant_products (i : I) (hf : ∀ j, BM (f j))
    (h : MeasurePreserving (fun y : I → K => y i) ρ η)
    (cent : (∫ x, f i x ∂η) = 0)
    (span : ∀ v, slotActive ρ η i v = v → v ∈ lineSpan (slotExact ρ η i))
    (constant : ¬ ∃ a, ExactProduct ρ a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂η, a i x = c) :
    (∫ y, ∏ j, f j (y j) ∂ρ) = 0 := by
  let H (y : I → K) := conj (∏ j ∈ univ.erase i, f j (y j))
  have hH : BM H := by
    choose C hc hb using fun j => (hf j).2
    refine ⟨Complex.conjCLE.continuous.measurable.comp ((univ.erase i).measurable_prod
      fun j _ => (hf j).1.comp (measurable_pi_apply j)), ∏ j ∈ univ.erase i, C j,
      prod_nonneg (fun j _ => hc j),fun y => ?_⟩
    unfold H
    rw [RCLike.norm_conj,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  let hw := bounded_memLp_two (ρ := ρ) hH
  let w := hw.toLp H
  let r := ((pull h)†) w
  have hr : r ∈ lineSpan (slotExact ρ η i) := by
    refine span r (slotActive_regression h w ⟨H,hw.coeFn_toLp,?_⟩)
    intro y z eq
    apply congrArg (conj : ℂ → ℂ)
    exact prod_congr rfl fun j hj => by rw [eq j (mem_erase.mp hj).1]
  let hv := bounded_memLp_two (ρ := η) (hf i)
  let v := hv.toLp (f i)
  have orth : v ∈ (Submodule.span ℂ (slotExact ρ η i))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro l hl
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨a,ha,ea⟩ := slotExact_product hl
      obtain ⟨c,ec⟩ := not_not.mp (fun ne => constant ⟨a,ha,ne⟩)
      rw [L2.inner_def]
      trans (∫ x, f i x ∂η) * conj c
      · rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards [ea,ec,hv.coeFn_toLp] with x e h' e'
        change ⟪l x,v x⟫_ℂ = _
        rw [RCLike.inner_apply,e,h',show v x = f i x from e']
      · rw [cent,zero_mul]
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul _ _ _ he => rw [inner_smul_left,he,mul_zero]
  have zero : ⟪r,v⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hr v orth)
  refine Eq.trans ?_ zero
  unfold r
  rw [adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  have ep : ⇑(pull h v) =ᵐ[ρ] fun y : I → K => f i (y i) :=
    (hv.comp_measurePreserving h).coeFn_toLp
  have ew : ⇑w =ᵐ[ρ] H := hw.coeFn_toLp
  filter_upwards [ew,ep] with y e e'
  rw [e,e',RCLike.inner_apply]
  simpa only [H,starRingEnd_self_apply] using
    (mul_prod_erase univ (fun j => f j (y j)) (mem_univ i)).symm

variable {m : Measure K} {k : ProbabilityMeasure (I → K)} {d : K → ℕ → Bool}
    {κ : Kernel (ℕ → Bool) K} [IsMarkovKernel κ]
    {ξ : Kernel (I → ℕ → Bool) (I → K)} [IsMarkovKernel ξ]

/-- A single marked slot suffices. The conditional tensor is nonzero
on a set of positive parameter measure, and a nonconstant exact product
exists there outside a null set. -/
theorem RotationData.nonconstant_of_span (R : RotationData k m d f κ ξ)
    (i : I) (hf : ∀ j, BM (f j))
    (span : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ v,
      slotActive (ξ q) (κ (q i)) i v = v → v ∈ lineSpan (slotExact (ξ q) (κ (q i)) i)) :
    ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      ∃ a, ExactProduct (ξ q) a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c := by
  intro bad
  apply R.signal
  filter_upwards [R.regular,span,bad] with q hq hs hb
  exact not_not.mpr (tensor_zero_of_constant_products i hf (hq.2.1 i) (hq.2.2.1 i) hs hb)

/-- Compare independently redrawn full parameters only at the marked
slot. The square witnesses need no measurable choice. We transfer the
scalar zero event back through the disintegration. -/
theorem RotationData.nonconstant_of_grouped [StandardBorelSpace K]
    (R : RotationData k m d f κ ξ) (i : I) (hf : ∀ j, BM (f j))
    {s : Kernel (ℕ → Bool) (I → ℕ → Bool)}
    (mix : k.toMeasure.map (rotationTuple d) = s ∘ₘ m.map d)
    (read : ∀ᵐ t ∂m.map d, ∀ᵐ q ∂s t, q i = t)
    (square : ∀ᵐ t ∂m.map d, ∀ᵐ q ∂s t, ∀ᵐ r ∂s t, GroupedCommon
      (Set.range fun v => slotActive (ξ q) (κ t) i (slotActive (ξ r) (κ t) i v))
      (slotExact (ξ q) (κ t) i) (slotExact (ξ r) (κ t) i)) :
    ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
      ∃ a, ExactProduct (ξ q) a ∧ ¬ ∃ c : ℂ, ∀ᵐ x ∂κ (q i), a i x = c := by
  intro bad
  apply R.signal
  have hm : Measurable (fun y : I → K => ∏ j, f j (y j)) :=
    univ.measurable_prod fun j _ => (hf j).1.comp (measurable_pi_apply j)
  suffices h : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), (∫ y, ∏ j, f j (y j) ∂ξ q) = 0 from
    h.mono fun _ hz => not_not.mpr hz
  rw [mix,Measure.comp_eq_comp_const_apply]
  apply Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun
    (hm.stronglyMeasurable.integral_kernel (κ := ξ)).measurable measurable_const)
  change ∀ᵐ t ∂m.map d, ∀ᵐ q ∂s t, (∫ y, ∏ j, f j (y j) ∂ξ q) = 0
  filter_upwards [read,square,fibre_transfer mix R.regular,fibre_transfer mix bad]
    with t hr hs hm hb
  have marg : ∀ᵐ q ∂s t, MeasurePreserving (fun y : I → K => y i) (ξ q) (κ t) := by
    filter_upwards [hr,hm] with q e hq
    rw [← e]
    exact hq.2.1 i
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have full := grouped_full_lists (fun q => slotActive (ξ q) (κ t) i)
    (fun q => slotExact (ξ q) (κ t) i) (marg.mono fun _ h => slotActive_projection h)
    (marg.mono fun _ h => slotActive_exact h) hs
  filter_upwards [hr,hm,hb,full] with q e hq hn h
  rw [← e] at h
  exact tensor_zero_of_constant_products i hf (hq.2.1 i) (hq.2.2.1 i)
    (fun v => (h v).mp) hn

end Dynamics.JointRotation.Join
