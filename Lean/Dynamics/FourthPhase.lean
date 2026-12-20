import Dynamics.FourthBase
import Dynamics.FourthLines
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact line orthogonality on the conditional rotation laws

Restore the isolated coordinate to a full tuple. The quotient of two
tuples has constant product, so the maximal proper product laws give
a dichotomy simultaneously at every slot.
-/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {I K : Type} [Fintype I] [MeasurableSpace K]
  {ρ : Measure (I → K)} {η : I → Measure K}

/-- The functions appearing in a full tuple have a constant product. -/
def ExactProduct (ρ : Measure (I → K)) (a : I → K → ℂ) : Prop :=
  (∀ i, Measurable (a i)) ∧ (∀ i x, ‖a i x‖ = 1) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ y ∂ρ, ∏ i, a i (y i) = c

/-- Reinsert the isolated coordinate, conjugating its partners. -/
theorem slotExact_product {i : I} {ν : Measure K} {v : Lp ℂ 2 ν}
    (hv : v ∈ slotExact ρ ν i) :
    ∃ a : I → K → ℂ, ExactProduct ρ a ∧ ⇑v =ᵐ[ν] a i := by
  obtain ⟨f,ef,mf,uf,g,c,mg,ug,hc,eq⟩ := hv
  let a (j : I) : K → ℂ :=
    if h : j ≠ i then fun x => conj (g ⟨j,h⟩ x) else f
  have ai : a i = f := by simp [a]
  refine ⟨a,⟨?_,?_,c,hc,?_⟩,by rwa [ai]⟩
  · intro j
    unfold a
    split
    · exact Complex.conjCLE.continuous.measurable.comp (mg _)
    · exact mf
  · intro j x
    unfold a
    split
    · rw [RCLike.norm_conj,ug]
    · exact uf _
  · filter_upwards [eq] with y hy
    let z := ∏ j : {j : I // j ≠ i}, g j (y j.val)
    have hz : ‖z‖ = 1 := by simp [z,norm_prod,ug]
    have rem : (∏ j ∈ univ.erase i, a j (y j)) = conj z := by
      rw [prod_subtype (p := fun j => j ≠ i) _ (by simp)]
      unfold z
      rw [map_prod]
      exact prod_congr rfl fun j _ => by simp [a,j.property]
    change f (y i) = c * z at hy
    rw [← mul_prod_erase _ _ (mem_univ i),ai,hy,rem,mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hz]
    norm_num

omit [Fintype I] in
private theorem tensor_pi (t : Finset I) (a : I → K → ℂ)
    (η : I → Measure K) [∀ i, IsProbabilityMeasure (η i)] :
    (∫ y : t → K, ∏ j : t, a j.val (y j) ∂Measure.pi (fun j : t => η j.val)) =
      ∏ j : t, ∫ x, a j.val x ∂η j.val := by
  exact @integral_fintype_prod_eq_prod ℂ _ t _ (fun _ => K) (fun j => a j.val)
    (fun j => ⟨η j.val⟩) (fun j => show SigmaFinite (η j.val) from inferInstance)

variable [IsProbabilityMeasure ρ] [∀ i, IsProbabilityMeasure (η i)]

omit [IsProbabilityMeasure ρ] in
private theorem proper_tensor
    (marg : ∀ i, MeasurePreserving (fun y : I → K => y i) ρ (η i))
    (proper : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (a : I → K → ℂ) (ma : ∀ i, Measurable (a i)) (t : Finset I) (ht : t ≠ univ) :
    (∫ y, ∏ j ∈ t, a j (y j) ∂ρ) = ∏ j ∈ t, ∫ y, a j (y j) ∂ρ := by
  let p := fun y : I → K => fun i : t => y i.val
  have mp : Measurable p := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mA : Measurable (fun y : t → K => ∏ j : t, a j.val (y j)) :=
    univ.measurable_prod fun j _ => (ma j.val).comp (measurable_pi_apply j)
  have eq := integral_map (μ := ρ) mp.aemeasurable mA.aestronglyMeasurable
  rw [show ρ.map p = _ from proper t ht,tensor_pi] at eq
  simp_rw [← prod_coe_sort t]
  refine eq.symm.trans (prod_congr rfl ?_)
  intro j _
  rw [← (marg j.val).map_eq,integral_map (marg j.val).aemeasurable
    (ma j.val).aestronglyMeasurable]

/-- Nonzero overlap at a single slot determines all partners up to
constant phases. The other alternative gives orthogonality at every slot. -/
theorem ExactProduct.partners {a b : I → K → ℂ}
    (ha : ExactProduct ρ a) (hb : ExactProduct ρ b) (hk : 3 ≤ Fintype.card I)
    (marg : ∀ i, MeasurePreserving (fun y : I → K => y i) ρ (η i))
    (proper : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val)) :
    (∀ i, (∫ x, ⟪a i x,b i x⟫_ℂ ∂η i) = 0) ∨
    (∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂η i, b i x = c * a i x) := by
  obtain ⟨ma,ua,c,hc,ea⟩ := ha
  obtain ⟨mb,ub,d,hd,eb⟩ := hb
  let f := fun i x => b i x * conj (a i x)
  have mf (i) : Measurable (f i) :=
    (mb i).mul (Complex.conjCLE.continuous.measurable.comp (ma i))
  have uf (i x) : ‖f i x‖ = 1 := by simp [f,norm_mul,ua,ub]
  have intf (i) : Integrable (fun y : I → K => f i (y i)) ρ :=
    (integrable_const (1 : ℝ)).mono' ((mf i).comp (measurable_pi_apply i)).aestronglyMeasurable
      (ae_of_all _ fun _ => (uf _ _).le)
  have ex : ∀ᵐ y ∂ρ, ∏ i, f i (y i) = d * conj c := by
    filter_upwards [ea,eb] with y h k
    unfold f
    rw [prod_mul_distrib,← map_prod,h,k]
  have ind (i : I) := proper_tensor marg proper f mf (univ.erase i)
    (by
      intro e
      have h : i ∈ univ.erase i := by rw [e]; exact mem_univ i
      exact (mem_erase.mp h).1 rfl)
  rcases Plane.partners hk (fun i (y : I → K) => f i (y i)) intf (fun i _ => uf _ _)
    (show ‖d * conj c‖ = 1 by simp [norm_mul,hc,hd]) ex ind with h | h
  · left
    intro i
    change (∫ x, f i x ∂η i) = 0
    rw [← (marg i).map_eq,integral_map (marg i).aemeasurable (mf i).aestronglyMeasurable]
    exact h i
  · right
    intro i
    let z := ∫ y, f i (y i) ∂ρ
    have hz : ‖z‖ = 1 := by
      obtain ⟨y,hy⟩ := (h i).exists
      change f i (y i) = z at hy
      rw [← hy,uf]
    refine ⟨z,hz,?_⟩
    rw [← (marg i).map_eq]
    apply (ae_map_iff (marg i).aemeasurable (measurableSet_eq_fun
      (mb i) (measurable_const.mul (ma i)))).mpr
    filter_upwards [h i] with y hy
    change f i (y i) = z at hy
    rw [← hy]
    unfold f
    rw [mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,ua]
    norm_num

theorem slotExact_phase (hk : 3 ≤ Fintype.card I)
    (marg : ∀ i, MeasurePreserving (fun y : I → K => y i) ρ (η i))
    (proper : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (i : I) (v : Lp ℂ 2 (η i)) (hv : v ∈ slotExact ρ (η i) i)
    (w : Lp ℂ 2 (η i)) (hw : w ∈ slotExact ρ (η i) i) :
    ⟪v,w⟫_ℂ = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • v := by
  obtain ⟨a,ha,ev⟩ := slotExact_product hv
  obtain ⟨b,hb,ew⟩ := slotExact_product hw
  rcases ha.partners hb hk marg proper with h | h
  · left
    rw [L2.inner_def]
    refine Eq.trans ?_ (h i)
    apply integral_congr_ae
    filter_upwards [ev,ew] with x e e'
    rw [e,e']
  · obtain ⟨c,hc,ec⟩ := h i
    right
    refine ⟨c,hc,?_⟩
    apply Lp.ext
    filter_upwards [ev,ew,ec,Lp.coeFn_smul c v] with x e e' h h'
    rw [e',h,h',Pi.smul_apply,smul_eq_mul,e]

omit [IsProbabilityMeasure ρ] in
theorem slotExact_inner_self {i : I} {ν : Measure K} [IsProbabilityMeasure ν] {v : Lp ℂ 2 ν}
    (hv : v ∈ slotExact ρ ν i) : ⟪v,v⟫_ℂ = 1 := by
  obtain ⟨f,ef,_,uf,_⟩ := hv
  rw [L2.inner_def]
  trans ∫ _ : K, (1 : ℂ) ∂ν
  · apply integral_congr_ae
    filter_upwards [ef] with x h
    rw [h,inner_self_eq_norm_sq_to_K,uf]
    norm_num
  · simp

variable {k : ProbabilityMeasure (I → K)} {m : Measure K}
  {d : K → ℕ → Bool} {f : I → K → ℂ} {κ : Kernel (ℕ → Bool) K} [IsMarkovKernel κ]
  {ξ : Kernel (I → ℕ → Bool) (I → K)} [IsMarkovKernel ξ]

theorem RotationData.slotExact_phase (h : RotationData k m d f κ ξ)
    (hk : 3 ≤ Fintype.card I) :
    ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ i,
      ∀ v ∈ slotExact (ξ q) (κ (q i)) i, ∀ w ∈ slotExact (ξ q) (κ (q i)) i,
        ⟪v,w⟫_ℂ = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • v := by
  filter_upwards [h.regular] with q hq
  exact Join.slotExact_phase (η := fun i => κ (q i)) hk hq.2.1 hq.2.2.2

/-- One exceptional set suffices even when the enumeration depends
on the parameter. Only distinctness modulo phase has to be checked. -/
theorem RotationData.slotExact_orthonormal (h : RotationData k m d f κ ξ)
    (hk : 3 ≤ Fintype.card I) :
    ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ i : I, ∀ (J : Type)
      (v : J → Lp ℂ 2 (κ (q i))), (∀ j, v j ∈ slotExact (ξ q) (κ (q i)) i) →
      (∀ a b, a ≠ b → ∀ c : ℂ, ‖c‖ = 1 → v b ≠ c • v a) →
      Orthonormal ℂ v := by
  filter_upwards [h.slotExact_phase hk] with q hq
  intro i J v hv ne
  rw [orthonormal_iff_ite]
  intro a b
  by_cases e : a = b
  · subst b
    rw [if_pos rfl]
    exact slotExact_inner_self (hv a)
  rw [if_neg e]
  exact (hq i _ (hv a) _ (hv b)).resolve_right fun ⟨c,hc,eq⟩ => ne a b e c hc eq

open TopologicalSpace

private theorem countable_orthonormal {H J : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SecondCountableTopology H]
    {g : J → H} (orth : Orthonormal ℂ g) : Countable J := by
  choose n hn using fun j => Metric.denseRange_iff.mp (denseRange_denseSeq H) (g j)
    (1 / 2) (by norm_num)
  apply Function.Injective.countable (f := n)
  intro i j e
  by_contra ne
  have h := hn i
  rw [e] at h
  have near := dist_triangle_right (g i) (g j) (denseSeq H (n j))
  have small : dist (g i) (g j) < 1 := by linarith [hn j]
  rw [dist_eq_norm] at small
  have sq := norm_sub_sq (𝕜 := ℂ) (g i) (g j)
  rw [orth.1 i,orth.1 j,orth.inner_eq_zero ne,map_zero] at sq
  nlinarith [norm_nonneg (g i - g j)]

/-- Each individual conditional law has a countable orthonormal list
representing all its exact lines. The list is selected pointwise here,
without a claim of joint measurability in the parameter. -/
theorem RotationData.slotExact_countable [StandardBorelSpace K]
    (h : RotationData k m d f κ ξ) (hk : 3 ≤ Fintype.card I) :
    ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ i : I,
      ∃ (J : Type) (_ : Countable J) (g : J → Lp ℂ 2 (κ (q i))),
        Orthonormal ℂ g ∧ (∀ j, g j ∈ slotExact (ξ q) (κ (q i)) i) ∧
        ∀ w ∈ slotExact (ξ q) (κ (q i)) i, ∃ j, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g j := by
  filter_upwards [h.slotExact_orthonormal hk] with q ho
  intro i
  let S := slotExact (ξ q) (κ (q i)) i
  let L := Set.range (fun w : S => Submodule.span ℂ ({w.val} : Set (Lp ℂ 2 (κ (q i)))))
  choose r hr using fun l : L => l.property
  let g := fun l : L => (r l).val
  have rep (l : L) : Submodule.span ℂ ({g l} : Set (Lp ℂ 2 (κ (q i)))) = l.val := hr l
  have orth : Orthonormal ℂ g := by
    apply ho i L g (fun l => (r l).property)
    intro a b ne c hc eq
    have unit : IsUnit c := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (hc.symm ▸ zero_lt_one))
    apply ne
    apply Subtype.ext
    rw [← rep b,eq,Submodule.span_singleton_smul_eq unit,rep a]
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  refine ⟨L,countable_orthonormal orth,g,orth,fun j => (r j).property,?_⟩
  intro w hw
  let l : L := ⟨Submodule.span ℂ ({w} : Set (Lp ℂ 2 (κ (q i)))),⟨⟨w,hw⟩,rfl⟩⟩
  have mem : w ∈ Submodule.span ℂ ({g l} : Set (Lp ℂ 2 (κ (q i)))) := by
    rw [rep l]
    exact Submodule.mem_span_singleton_self w
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨l,c,?_,eq.symm⟩
  have sq : ‖w‖ ^ 2 = 1 ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ,slotExact_inner_self hw]
    norm_num
  have nw : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp sq
  rwa [← eq,norm_smul,orth.1,mul_one] at nw

end Dynamics.JointRotation.Join
