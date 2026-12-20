import Dynamics.AdvanceLabelsCover
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

-- Source module Dynamics.AdvanceMarkedSelection
section
/-! Choosing a typical global on a lifted law space. -/

open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  {q : ℕ → A → ℝ} {u : Ultrafilter ℕ} {g : A → ProbabilityMeasure K} {ν : Measure K}

/-- The same limiting law distribution works for every measure-preserving
extension, every conull side condition and every countable list of profiles.
The signal is carried by the individual law, after selecting the global.
Nonvanishing on the extension is deduced from the averaged law. -/
theorem NestedLimit.select_profiles (h : NestedLimit q u g ν)
    {F : K → ℂ} (hF : Continuous F) (hn : (∫ y, F y ∂ν) ≠ 0) :
    letI : MeasurableSpace (ProbabilityMeasure K) := borel _
    ∃ σ : Measure (ProbabilityMeasure K), IsProbabilityMeasure σ ∧
      (∀ G : ProbabilityMeasure K → ℂ, Continuous G →
        Tendsto (fun n => expect (q n) (fun p => G (g p))) (u : Filter ℕ)
          (𝓝 (∫ θ, G θ ∂σ))) ∧
      ∀ {B I : Type} [MeasurableSpace B] [Countable I] (τ : Measure B)
        (r : B → ProbabilityMeasure K), MeasurePreserving r τ σ →
        ∀ (P : I → Set B) (Good : B → Prop), (∀ᵐ b ∂τ, Good b) →
        ∃ b, Good b ∧ Occurs q u g (r b) ∧
          (∫ y, F y ∂(r b : Measure K)) ≠ 0 ∧ RobustProfiles τ P b := by
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  letI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  obtain ⟨σ,hσ,ht,hb,hs⟩ := h
  refine ⟨σ,hσ,ht,?_⟩
  intro B I _ _ τ r hr P Good hG
  have ne : (∫ b, ∫ y, F y ∂(r b : Measure K) ∂τ) ≠ 0 := by
    have htest := (continuous_law_test hF).aestronglyMeasurable (μ := τ.map r)
    rw [← integral_map hr.measurable.aemeasurable htest,hr.map_eq,hb F hF]
    exact hn
  exact choose_profile (r := r) (hr.quasiMeasurePreserving.ae hs) ne hG P

end Dynamics.JointRotation.Join
end
end

-- Source module Dynamics.AdvanceMarkedSpan
section
/-!
Projection truncations for the profile argument. Each active index can
carry a whole fibrewise line space (including variable coefficients).
Approximants consist of the actual projections of the fixed input.
-/

open Filter MeasureTheory Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

variable {I B H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def activeSpan (V : I → Submodule ℂ H) (P : I → Set B) (b : B) :=
  Submodule.span ℂ {y | ∃ i, b ∈ P i ∧ y ∈ V i}

private theorem finite_support {V : I → Submodule ℂ H} {P : I → Set B}
    {b : B} {y : H} (hy : y ∈ activeSpan V P b) :
    ∃ s : Finset I, (∀ i ∈ s, b ∈ P i) ∧
      ∀ r : H, (∀ i ∈ s, ∀ z ∈ V i, ⟪z,r⟫_ℂ = 0) → ⟪y,r⟫_ℂ = 0 := by
  unfold activeSpan at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi,hm⟩ := hz
    exact ⟨{i},by simpa using hi,fun r h => h i (mem_singleton_self i) z hm⟩
  | zero => exact ⟨∅,by simp,fun _ _ => inner_zero_left _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs,he⟩ := hx
    obtain ⟨t,ht,hf⟩ := hy
    refine ⟨s ∪ t,fun i hi => (mem_union.mp hi).elim (hs i) (ht i),fun r h => ?_⟩
    rw [inner_add_left,he r (fun i hi => h i (mem_union_left _ hi)),
      hf r (fun i hi => h i (mem_union_right _ hi)),zero_add]
  | smul c x _ hx =>
    obtain ⟨s,hs,he⟩ := hx
    exact ⟨s,hs,fun r h => by rw [inner_smul_left,he r h,mul_zero]⟩

/-- Orthogonal projection onto finitely many active summands is at least
as accurate as any element in the span of those same summands. -/
theorem truncate_active {V : I → Submodule ℂ H} {P : I → Set B} {b : B} {x : H}
    (orth : ∀ i j, i ≠ j → ∀ y ∈ V i, ∀ z ∈ V j, ⟪y,z⟫_ℂ = 0)
    (hx : x ∈ closure (activeSpan V P b : Set H))
    (p : I → H) (proj : ∀ i, b ∈ P i → p i ∈ V i ∧ x - p i ∈ (V i)ᗮ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset I, (∀ i ∈ s, b ∈ P i) ∧ ‖x - ∑ i ∈ s, p i‖ < δ := by
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx δ hd
  obtain ⟨s,hs,hr⟩ := finite_support hy
  let r := x - ∑ i ∈ s, p i
  have hres (i) (hi : i ∈ s) (z) (hz : z ∈ V i) : ⟪z,r⟫_ℂ = 0 := by
    unfold r
    rw [inner_sub_right,inner_sum,sum_eq_single_of_mem i hi,← inner_sub_right]
    · exact (Submodule.mem_orthogonal _ _).mp (proj i (hs i hi)).2 z hz
    · intro j hj hne
      exact orth i j hne.symm z hz (p j) (proj j (hs j hj)).1
  have hsum : ⟪∑ i ∈ s, p i,r⟫_ℂ = 0 := by
    rw [sum_inner]
    exact sum_eq_zero fun i hi => hres i hi (p i) (proj i (hs i hi)).1
  have id : ⟪x-y,r⟫_ℂ = ⟪r,r⟫_ℂ := by
    conv_rhs => lhs; unfold r
    rw [inner_sub_left,hr r hres,inner_sub_left,hsum]
  have h := norm_inner_le_norm (𝕜 := ℂ) (x-y) r
  rw [id,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _),sq] at h
  refine ⟨s,hs,?_⟩
  change ‖r‖ < δ
  rw [dist_eq_norm] at he
  by_cases hr0 : r = 0
  · simpa [hr0] using hd
  exact (le_of_mul_le_mul_right h (norm_pos_iff.mpr hr0)).trans_lt he

variable {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

/-- Description by orthogonal summands, with no convergence or finite
approximation assumption. For each active index, ψ represents the
projection by the membership and residual orthogonality conditions. -/
def ProfileSpan (η : Measure Y) (P : I → Set B) (b : B) (f : Y → ℂ) (ψ : I → Y → ℂ) : Prop :=
  ∃ (x : Lp ℂ 2 η) (V : I → Submodule ℂ (Lp ℂ 2 η)), (⇑x =ᵐ[η] f) ∧
    (∀ i j, i ≠ j → ∀ y ∈ V i, ∀ z ∈ V j, ⟪y,z⟫_ℂ = 0) ∧
    x ∈ closure (activeSpan V P b : Set (Lp ℂ 2 η)) ∧
    ∀ i, b ∈ P i → ∃ p : Lp ℂ 2 η, p ∈ V i ∧ x - p ∈ (V i)ᗮ ∧ ⇑p =ᵐ[η] ψ i

omit [IsProbabilityMeasure η] in
private theorem coe_sum (p : I → Lp ℂ 2 η) (s : Finset I) :
    ⇑(∑ i ∈ s, p i) =ᵐ[η] (fun y => ∑ i ∈ s, p i y) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Lp.coeFn_zero ℂ 2 η
  | @insert i s hi ih =>
    rw [sum_insert hi]
    filter_upwards [Lp.coeFn_add (p i) (∑ j ∈ s, p j),ih] with y hy he
    rw [hy,Pi.add_apply,he,sum_insert hi]

theorem l1_of_l2 (x : Lp ℂ 2 η) : (∫ y, ‖x y‖ ∂η) ≤ ‖x‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable x),
    ← eLpNorm_one_eq_lintegral_enorm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable x))

theorem ProfileSpan.slotApprox {P : I → Set B} {b : B} {f : Y → ℂ} {ψ : I → Y → ℂ}
    (h : ProfileSpan η P b f ψ) (hψ : ∀ i, BM (ψ i)) :
    SlotApprox η (fun F => ∃ s : Finset I, (∀ i ∈ s, b ∈ P i) ∧
      F = fun y => ∑ i ∈ s, ψ i y) f := by
  obtain ⟨x,V,hx,orth,cl,pr⟩ := h
  have chooseP (i) : ∃ p : Lp ℂ 2 η, b ∈ P i → p ∈ V i ∧ x - p ∈ (V i)ᗮ ∧ ⇑p =ᵐ[η] ψ i := by
    by_cases hi : b ∈ P i
    · obtain ⟨p,hp⟩ := pr i hi
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose p hp using chooseP
  intro δ hd
  obtain ⟨s,hs,he⟩ := truncate_active orth cl p
    (fun i hi => ⟨(hp i hi).1,(hp i hi).2.1⟩) hd
  choose C hc hC using fun i => (hψ i).2
  have bm : BM (fun y => ∑ i ∈ s, ψ i y) :=
    ⟨s.measurable_sum (fun i _ => (hψ i).1),∑ i ∈ s, C i,sum_nonneg (fun i _ => hc i),
      fun y => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hC i y)⟩
  refine ⟨_,bm,⟨s,hs,rfl⟩,?_⟩
  have terms : ∀ᵐ y ∂η, ∀ i ∈ s, p i y = ψ i y :=
    (Filter.eventually_all_finset s).mpr fun i hi => (hp i (hs i hi)).2.2
  apply le_trans _ ((l1_of_l2 _).trans he.le)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x (∑ i ∈ s, p i),hx,coe_sum p s,terms] with y hy hx' hv ht
  rw [hy,Pi.sub_apply,hx',hv,sum_congr rfl ht]

end Dynamics.JointRotation.Join
end
end

-- Source module Dynamics.AdvanceMarkedProjection
section
/-! Passage from the single-coordinate identity (T) to the projected
product on the original space. Responses are represented by the conjugate
of the conditional mean so the complex inner product is linear in the test. -/

open Filter MeasureTheory Topology Finset Function
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join

variable {I K Y : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Y]
  {η : Measure Y} {x : Y → K} {γ : ProbabilityMeasure (I → Y)}
  {k : ProbabilityMeasure (I → K)} {V : I → Submodule ℂ (Lp ℂ 2 η)}
  {f g : I → K → ℂ}

/-- Original-measurable vectors in the lifted L² space. -/
def FromBase (x : Y → K) (v : Lp ℂ 2 η) : Prop :=
  ∃ r : K → ℂ, Measurable r ∧ ⇑v =ᵐ[η] r ∘ x

def response (γ : ProbabilityMeasure (I → Y)) (x : Y → K) (i : I)
    (F : I → K → ℂ) (v : Lp ℂ 2 η) :=
  ∫ y : I → Y, (∏ j ∈ univ.erase i, F j (x (y j))) * v (y i) ∂(γ : Measure (I → Y))

/-- Integral form of (T), tested against every lifted L² observable. -/
def SlotIdentity (γ : ProbabilityMeasure (I → Y)) (η : Measure Y) (x : Y → K) : Prop :=
  ∀ i : I, ∀ F : I → K → ℂ, (∀ j, BM (F j)) →
    ∃ r : Lp ℂ 2 η, FromBase x r ∧ ∀ v, response γ x i F v = ⟪r,v⟫_ℂ

/-- Input supplied by the active-space computation on the extension.
The spaces need not themselves consist of original-measurable vectors. -/
def ActiveResponse (γ : ProbabilityMeasure (I → Y)) (x : Y → K)
    (V : I → Submodule ℂ (Lp ℂ 2 η)) : Prop :=
  ∀ i : I, ∀ F : I → K → ℂ, (∀ j, BM (F j)) →
    ∀ v ∈ (V i)ᗮ, response γ x i F v = 0

/-- The residual is orthogonal only to the original-measurable part
of the closed active space, not to the whole lifted space. -/
def BaseResidual (x : Y → K) (W : Submodule ℂ (Lp ℂ 2 η)) (f g : K → ℂ) : Prop :=
  ∃ d : Lp ℂ 2 η, ⇑d =ᵐ[η] (fun y => f (x y) - g (x y)) ∧
    ∀ r ∈ W.topologicalClosure, FromBase x r → ⟪r,d⟫_ℂ = 0

theorem SlotIdentity.active (hT : SlotIdentity γ η x) (ha : ActiveResponse γ x V)
    (i : I) (F : I → K → ℂ) (hF : ∀ j, BM (F j)) :
    ∃ r ∈ (V i).topologicalClosure, FromBase x r ∧ ∀ v, response γ x i F v = ⟪r,v⟫_ℂ := by
  obtain ⟨r,hr,he⟩ := hT i F hF
  refine ⟨r,?_,hr,he⟩
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact (Submodule.mem_orthogonal _ _).mpr fun v hv =>
    inner_eq_zero_symm.mp ((he v).symm.trans (ha i F hF v hv))

private theorem product_integrable (k : ProbabilityMeasure (I → K)) (hf : ∀ i, BM (f i)) :
    Integrable (fun y : I → K => ∏ i, f i (y i)) (k : Measure (I → K)) := by
  choose C hC hb using fun i => (hf i).2
  apply BM.int
  refine ⟨univ.measurable_prod fun i _ => (hf i).1.comp (measurable_pi_apply i),
    ∏ i, C i,prod_nonneg fun i _ => hC i,fun y => ?_⟩
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i _)

/-- Replacing one coordinate, holding the other slots arbitrary. -/
theorem SlotIdentity.replace_one (hT : SlotIdentity γ η x) (ha : ActiveResponse γ x V)
    (hs : Sides η γ) (lift : MeasurePreserving (fun y i => x (y i))
      (γ : Measure (I → Y)) (k : Measure (I → K)))
    (i : I) (F : I → K → ℂ) (hF : ∀ j, BM (F j))
    {G H : K → ℂ} (hG : BM G) (hH : BM H) (res : BaseResidual x (V i) G H) :
    tensorValue (update F i G) k = tensorValue (update F i H) k := by
  obtain ⟨r,hr,base,hR⟩ := hT.active ha i F hF
  obtain ⟨d,hd,orth⟩ := res
  have hp : MeasurePreserving (fun y : I → Y => y i) (γ : Measure (I → Y)) η :=
    ⟨measurable_pi_apply i,hs i⟩
  have hgd := product_integrable k (bm_update hF i hG)
  have hhd := product_integrable k (bm_update hF i hH)
  apply sub_eq_zero.mp
  unfold tensorValue
  rw [← integral_sub hgd hhd]
  refine Eq.trans ?_ ((hR d).trans (orth r hr base))
  have ht := (hgd.sub hhd).aestronglyMeasurable
  rw [← lift.map_eq] at ht ⊢
  refine (integral_map lift.measurable.aemeasurable ht).trans ?_
  apply integral_congr_ae
  filter_upwards [hp.quasiMeasurePreserving.ae hd] with y hy
  change (∏ j, update F i G j (x (y j))) - (∏ j, update F i H j (x (y j))) =
    (∏ j ∈ univ.erase i, F j (x (y j))) * d (y i)
  change d (y i) = G (x (y i)) - H (x (y i)) at hy
  rw [factor_update F i G (fun j h => h (x (y j))),factor_update F i H (fun j h => h (x (y j))),
    hy,mul_sub]

/-- All slot projections preserve the original marked tensor integral.
Only the extension responses are assumed active. Their simultaneous
membership in the base subspace is obtained from the identity (T). -/
theorem projection_identity (hT : SlotIdentity γ η x) (ha : ActiveResponse γ x V)
    (hs : Sides η γ) (lift : MeasurePreserving (fun y i => x (y i))
      (γ : Measure (I → Y)) (k : Measure (I → K)))
    (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i))
    (res : ∀ i, BaseResidual x (V i) (f i) (g i)) :
    tensorValue g k = tensorValue f k := by
  let F (s : Finset I) (j : I) := if j ∈ s then g j else f j
  have bm (s : Finset I) (j : I) : BM (F s j) := by
    unfold F
    split
    · exact hg j
    exact hf j
  have aux (s : Finset I) : tensorValue (F s) k = tensorValue f k := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have left : update (F s) i (f i) = F s := by
        funext j
        by_cases hj : j = i
        · subst j; rw [update_self]; simp [F,hi]
        exact update_of_ne hj _ _
      have right : update (F s) i (g i) = F (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; rw [update_self]; simp [F]
        simp [update_of_ne hj,F,hj]
      have e := hT.replace_one ha hs lift i (F s) (bm s) (hf i) (hg i) (res i)
      rw [left,right] at e
      exact e.symm.trans ih
  simpa [F] using aux univ

end Dynamics.JointRotation.Join
end
end
