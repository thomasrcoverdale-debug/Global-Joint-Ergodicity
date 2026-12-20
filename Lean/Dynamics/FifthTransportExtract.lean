import Dynamics.FourthDictionary

/-!
# A measurable exact tuple detected at the marked slot

The regression argument from FourthSpan only needs orthogonality to
every exact line. Countability of the enumerating family then yields
one fixed measurable family of tuples on a positive part of the signal.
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
theorem tensor_zero_of_zero_coefficients (i : I) (hf : ∀ j, BM (f j))
    (h : MeasurePreserving (fun y : I → K => y i) ρ η)
    (span : ∀ v, slotActive ρ η i v = v → v ∈ lineSpan (slotExact ρ η i))
    (zero : ∀ a, ExactProduct ρ a → (∫ x, f i x * conj (a i x) ∂η) = 0) :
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
      rw [L2.inner_def,← zero a ha]
      apply integral_congr_ae
      filter_upwards [ea,hv.coeFn_toLp] with x e e'
      change ⟪l x,v x⟫_ℂ = _
      rw [RCLike.inner_apply,e,show v x = f i x from e']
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

variable {Q : Type} [MeasurableSpace Q] [StandardBorelSpace K] [StandardBorelSpace Q]
    {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ]
    {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {π : Measure Q}

/-- The tensor signal and the detected coefficient are nonzero at the
same parameters on a set of positive outer measure. -/
theorem extract_marked_hit (hk : 3 ≤ Fintype.card I) (i : I) (hf : ∀ j, BM (f j))
    (reg : ∀ᵐ q ∂π, AllProper ξ η q)
    (hit : ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
      ∀ v, slotActive (ξ q) (η i q) i v = v → v ∈ lineSpan (slotExact (ξ q) (η i q) i)) :
    ∃ G : Q → I → K → ℂ, (∀ j, Measurable (fun z : Q × K => G z.1 j z.2)) ∧
      (∀ q, ExactProduct (ξ q) (G q)) ∧
      ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
        (∫ x, f i x * conj (G q i x) ∂η i q) ≠ 0 := by
  obtain ⟨G,mG,eG,cover⟩ := enumerate_exact hk reg
  by_contra bad
  have miss (n : I → ℕ) : ∀ᵐ q ∂π, ¬ ((∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
      (∫ x, f i x * conj (G n q i x) ∂η i q) ≠ 0) :=
    not_frequently.mp fun h => bad ⟨G n,mG n,fun q => eG q n,h⟩
  apply hit
  filter_upwards [reg,cover,ae_all_iff.mpr miss] with q hq hc hm h
  obtain ⟨nz,hs⟩ := h
  apply nz
  refine tensor_zero_of_zero_coefficients i hf (hq.1 i) hs fun a ha => ?_
  obtain ⟨n,hn⟩ := hc a ha
  obtain ⟨z,_,ez⟩ := hn i
  have hz : (∫ x, f i x * conj (G n q i x) ∂η i q) = 0 :=
    not_ne_iff.mp fun h => hm n ⟨nz,h⟩
  calc
    _ = ∫ x, conj z * (f i x * conj (G n q i x)) ∂η i q := by
      apply integral_congr_ae
      filter_upwards [ez] with x ex
      rw [ex,map_mul,mul_left_comm]
    _ = 0 := by rw [integral_const_mul,hz,mul_zero]

theorem extract_marked_signal (hk : 3 ≤ Fintype.card I) (i : I) (hf : ∀ j, BM (f j))
    (reg : ∀ᵐ q ∂π, AllProper ξ η q)
    (span : ∀ᵐ q ∂π, ∀ v, slotActive (ξ q) (η i q) i v = v →
      v ∈ lineSpan (slotExact (ξ q) (η i q) i))
    (sig : ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0) :
    ∃ G : Q → I → K → ℂ, (∀ j, Measurable (fun z : Q × K => G z.1 j z.2)) ∧
      (∀ q, ExactProduct (ξ q) (G q)) ∧
      ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
        (∫ x, f i x * conj (G q i x) ∂η i q) ≠ 0 :=
  extract_marked_hit hk i hf reg (sig.and_eventually span)

theorem extract_marked_exact (hk : 3 ≤ Fintype.card I) (i : I) (hf : ∀ j, BM (f j))
    (reg : ∀ᵐ q ∂π, AllProper ξ η q)
    (span : ∀ᵐ q ∂π, ∀ v, slotActive (ξ q) (η i q) i v = v →
      v ∈ lineSpan (slotExact (ξ q) (η i q) i))
    (sig : ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0) :
    ∃ G : Q → I → K → ℂ, (∀ j, Measurable (fun z : Q × K => G z.1 j z.2)) ∧
      (∀ q, ExactProduct (ξ q) (G q)) ∧
      ∃ᶠ q in ae π, (∫ x, f i x * conj (G q i x) ∂η i q) ≠ 0 := by
  obtain ⟨G,mG,eG,hG⟩ := extract_marked_signal hk i hf reg span sig
  exact ⟨G,mG,eG,hG.mono fun _ h => h.2⟩

/-- The same family can be kept on a measurable set of positive mass
with a fixed positive lower bound on both quantities. -/
theorem extract_marked_where (hk : 3 ≤ Fintype.card I) (i : I) (hf : ∀ j, BM (f j))
    (reg : ∀ᵐ q ∂π, AllProper ξ η q)
    (hit : ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0 ∧
      ∀ v, slotActive (ξ q) (η i q) i v = v → v ∈ lineSpan (slotExact (ξ q) (η i q) i)) :
    ∃ G : Q → I → K → ℂ, (∀ j, Measurable (fun z : Q × K => G z.1 j z.2)) ∧
      (∀ q, ExactProduct (ξ q) (G q)) ∧
      ∃ δ > (0 : ℝ), ∃ S : Set Q, MeasurableSet S ∧ 0 < π S ∧ ∀ q ∈ S,
        δ < ‖∫ y, ∏ j, f j (y j) ∂ξ q‖ ∧
        δ < ‖∫ x, f i x * conj (G q i x) ∂η i q‖ := by
  obtain ⟨G,mG,eG,hG⟩ := extract_marked_hit hk i hf reg hit
  let H (q : Q) := ∫ y, ∏ j, f j (y j) ∂ξ q
  let C (q : Q) := ∫ x, f i x * conj (G q i x) ∂η i q
  have mh : Measurable (fun y : I → K => ∏ j, f j (y j)) :=
    univ.measurable_prod fun j _ => (hf j).1.comp (measurable_pi_apply j)
  have mc : Measurable (fun z : Q × K => f i z.2 * conj (G z.1 i z.2)) :=
    ((hf i).1.comp measurable_snd).mul (Complex.conjCLE.continuous.measurable.comp (mG i))
  have mH : Measurable H := (mh.stronglyMeasurable.integral_kernel (κ := ξ)).measurable
  have mC : Measurable C :=
    (mc.stronglyMeasurable.integral_kernel_prod_right' (κ := η i)).measurable
  let S (n : ℕ) := {q | 1 / ((n : ℝ) + 1) < min ‖H q‖ ‖C q‖}
  have ex : ∃ n, 0 < π (S n) := by
    by_contra! h
    have out (n) : ∀ᵐ q ∂π, q ∉ S n := by
      simpa [ae_iff] using nonpos_iff_eq_zero.mp (h n)
    apply hG
    filter_upwards [ae_all_iff.mpr out] with q hq hh
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt
      (lt_min (norm_pos_iff.mpr hh.1) (norm_pos_iff.mpr hh.2))
    exact hq n hn
  obtain ⟨n,hn⟩ := ex
  exact ⟨G,mG,eG,1 / ((n : ℝ) + 1),by positivity,S n,
    measurableSet_lt measurable_const (mH.norm.min mC.norm),hn,fun _ h => lt_min_iff.mp h⟩

theorem extract_marked_bound (hk : 3 ≤ Fintype.card I) (i : I) (hf : ∀ j, BM (f j))
    (reg : ∀ᵐ q ∂π, AllProper ξ η q)
    (span : ∀ᵐ q ∂π, ∀ v, slotActive (ξ q) (η i q) i v = v →
      v ∈ lineSpan (slotExact (ξ q) (η i q) i))
    (sig : ∃ᶠ q in ae π, (∫ y, ∏ j, f j (y j) ∂ξ q) ≠ 0) :
    ∃ G : Q → I → K → ℂ, (∀ j, Measurable (fun z : Q × K => G z.1 j z.2)) ∧
      (∀ q, ExactProduct (ξ q) (G q)) ∧
      ∃ δ > (0 : ℝ), ∃ S : Set Q, MeasurableSet S ∧ 0 < π S ∧ ∀ q ∈ S,
        δ < ‖∫ y, ∏ j, f j (y j) ∂ξ q‖ ∧
        δ < ‖∫ x, f i x * conj (G q i x) ∂η i q‖ :=
  extract_marked_where hk i hf reg (sig.and_eventually span)

end Dynamics.JointRotation.Join
