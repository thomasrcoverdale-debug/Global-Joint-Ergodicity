import Dynamics.AdvanceSquareRegression
import Dynamics.JRotationPure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Prod

-- Source module Dynamics.PlaneLists
section
/-! The diagonal fibre of the local-lists argument. Instead of averaging
projections we take their essential common kernel directly. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {P Q : X → U →L[ℂ] U}

/-- If the exact lines belong to the active space, and the range of the
product of two independent active projections lies in the first exact
span, then almost every active space equals its exact span.
No diagonal atom or pointwise specialization to a null pair is used. -/
theorem local_lists [SecondCountableTopology U]
    (hp : ∀ᵐ i ∂μ, (P i)† = P i ∧ P i ∘L P i = P i)
    (hq : ∀ᵐ i ∂μ, (Q i)† = Q i ∧ P i ∘L Q i = Q i)
    (shared : ∀ᵐ i ∂μ, ∀ᵐ j ∂μ, Q i ∘L (P i ∘L P j) = P i ∘L P j) :
    ∀ᵐ i ∂μ, P i = Q i := by
  filter_upwards [hp,hq,shared,kills_null μ P] with i hi qi hs hk
  have qip : Q i ∘L P i = Q i := by
    simpa only [adjoint_comp,hi.1,qi.1] using congrArg adjoint qi.2
  ext u
  have hn : P i u - Q i u ∈ nullFamily μ P := by
    change ∀ᵐ j ∂μ, P j (P i u - Q i u) = 0
    filter_upwards [hp,hs] with j hj he
    rw [← comp_assoc,qip] at he
    have ha := congrArg adjoint he
    rw [adjoint_comp,adjoint_comp,hi.1,hj.1,qi.1] at ha
    rw [map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun ha u).symm
  have eq := hk _ hn
  rw [map_sub,← comp_apply,hi.2,← comp_apply,qi.2,sub_eq_zero] at eq
  exact eq

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneExact
section
/-! Orthogonality and unique partners for exact tuples. The inputs are
the actual coordinatewise quotients of two tuples. Only the maximal
proper marginal identity for each quotient tensor is needed. -/
open MeasureTheory Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem equal_means (hk : 3 ≤ Fintype.card ι) (a : ι → ℝ)
    (bd : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (eq : ∀ i, a i = ∏ j ∈ univ.erase i, a j) :
    (∀ i, a i = 0) ∨ (∀ i, a i = 1) := by
  have sq (i : ι) : a i * a i = ∏ j, a j := by
    calc
      _ = a i * ∏ j ∈ univ.erase i, a j := congrArg (a i * ·) (eq i)
      _ = _ := mul_prod_erase _ _ (mem_univ i)
  have same (i j : ι) : a i = a j := by
    have e := (sq i).trans (sq j).symm
    nlinarith [(bd i).1,(bd j).1]
  by_cases h : ∀ i, a i = 0
  · exact .inl h
  push_neg at h
  obtain ⟨j,hj⟩ := h
  right
  intro i
  have hpos : 0 < a i := (bd i).1.lt_of_ne (by rw [same i j]; exact hj.symm)
  have e : a i = a i ^ (Fintype.card ι - 1) := by
    calc
      _ = ∏ j ∈ univ.erase i, a i :=
        (eq i).trans (prod_congr rfl fun j _ => same j i)
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ i),card_univ]
  have hl : a i ≤ a i ^ 2 := e.trans_le (pow_le_pow_of_le_one hpos.le (bd i).2 (by omega))
  nlinarith [(bd i).2]

theorem saturated_mean {f : Ω → ℂ} (hf : Integrable f μ) (hu : ∀ w, ‖f w‖ = 1)
    (hm : ‖∫ w, f w ∂μ‖ = 1) :
    ∀ᵐ w ∂μ, f w = ∫ t, f t ∂μ := by
  let m := ∫ w, f w ∂μ
  let g := fun w => conj m * f w
  have h1 (w) : ‖g w‖ = 1 := by simp [g,norm_mul,hu,m,hm]
  have hg : Integrable g μ := hf.const_mul _
  have he : (∫ w, g w ∂μ) = 1 := by
    unfold g
    rw [integral_const_mul, mul_comm]
    change m * conj m = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖m‖ = 1 from hm]
    norm_num
  have hz : ∀ᵐ w ∂μ, 1 - (g w).re = 0 := by
    apply (integral_eq_zero_iff_of_nonneg
      (f := fun w => 1 - (g w).re) (fun w => sub_nonneg.mpr
        ((Complex.re_le_norm _).trans_eq (h1 w))) ((integrable_const _).sub hg.re)).mp
    have hi : Integrable (fun w => (g w).re) μ := hg.re
    have hEq : (∫ w, (g w).re ∂μ) = (∫ w, g w ∂μ).re := integral_re hg
    rw [integral_sub (integrable_const (1:ℝ)) hi,hEq,he]
    simp
  filter_upwards [hz] with w hw
  have re : (g w).re = 1 := (sub_eq_zero.mp hw).symm
  have hsq := (Complex.normSq_eq_norm_sq (g w)).trans (congrArg (· ^ 2) (h1 w))
  rw [Complex.normSq_apply,re] at hsq
  have eq : g w = 1 := Complex.ext re (by
    rw [Complex.one_im]
    apply mul_self_eq_zero.mp
    simpa using hsq)
  have hmul : m * conj m = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖m‖ = 1 from hm]; norm_num
  change f w = m
  calc
    _ = m * g w := by rw [show g w = conj m * f w from rfl,← mul_assoc,hmul,one_mul]
    _ = m := by rw [eq,mul_one]

/-- For two tuples, take f to be the first tuple times the conjugate of
the second. Either all coordinate inner products vanish, or all quotients
are constant. -/
theorem partners (hk : 3 ≤ Fintype.card ι) (f : ι → Ω → ℂ)
    (hf : ∀ i, Integrable (f i) μ) (hu : ∀ i w, ‖f i w‖ = 1)
    {c : ℂ} (hc : ‖c‖ = 1)
    (hex : ∀ᵐ w ∂μ, ∏ i, f i w = c)
    (hind : ∀ i, (∫ w, ∏ j ∈ univ.erase i, f j w ∂μ) =
      ∏ j ∈ univ.erase i, ∫ w, f j w ∂μ) :
    (∀ i, (∫ w, f i w ∂μ) = 0) ∨
    (∀ i, ∀ᵐ w ∂μ, f i w = ∫ t, f i t ∂μ) := by
  let a := fun i => ‖∫ w, f i w ∂μ‖
  have bd (i) : 0 ≤ a i ∧ a i ≤ 1 := by
    refine ⟨norm_nonneg _, (norm_integral_le_integral_norm _).trans ?_⟩
    simp [hu]
  have eq (i) : a i = ∏ j ∈ univ.erase i, a j := by
    have ee : (∏ j ∈ univ.erase i, ∫ w, f j w ∂μ) = c * conj (∫ w, f i w ∂μ) := by
      rw [← hind,← integral_conj,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hex] with w hw
      have h1 : f i w * conj (f i w) = 1 := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
      rw [← hw,← mul_prod_erase _ _ (mem_univ i),mul_comm (f i w),mul_assoc,h1,mul_one]
    have h := congrArg norm ee
    rw [norm_prod, norm_mul,hc,one_mul,RCLike.norm_conj] at h
    exact h.symm
  rcases equal_means hk a bd eq with h|h
  · exact .inl (fun i => norm_eq_zero.mp (h i))
  · exact .inr (fun i => saturated_mean (hf i) (hu i) (h i))

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneLocal
section
/-! Consequences of exactness on common ranges. Orthogonality is stated
for chosen representatives, with one normalized vector per line. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

abbrev lineSpan (S : Set U) : Submodule ℂ U := (Submodule.span ℂ S)ᗮᗮ

def lineProj (S : Set U) : U →L[ℂ] U :=
  (lineSpan S).subtypeL ∘L (lineSpan S).orthogonalProjection

theorem lineProj_fixes (S : Set U) {u : U} (hu : u ∈ lineSpan S) : lineProj S u = u :=
  congrArg (fun v : lineSpan S => (v : U))
    (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨u,hu⟩ : lineSpan S))

theorem lineProj_range (S : Set U) (u : U) : lineProj S u ∈ lineSpan S :=
  ((lineSpan S).orthogonalProjection u).property

theorem lineSpan_fix {S : Set U} {P : U →L[ℂ] U} (h : ∀ u ∈ S, P u = u) :
    ∀ u ∈ lineSpan S, P u = u := by
  have le : Submodule.span ℂ S ≤ LinearMap.ker (P - ContinuousLinearMap.id ℂ U).toLinearMap := by
    refine Submodule.span_le.mpr fun u hu => ?_
    change P u - u = 0
    rw [h u hu,sub_self]
  have hk : IsClosed ((LinearMap.ker (P - ContinuousLinearMap.id ℂ U).toLinearMap) : Set U) :=
    isClosed_eq (P - ContinuousLinearMap.id ℂ U).continuous continuous_const
  have lt := Submodule.orthogonal_orthogonal_monotone le
  rw [Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_orthogonal_eq_closure,
    hk.submodule_topologicalClosure_eq] at lt
  intro u hu
  rw [lineSpan,Submodule.orthogonal_orthogonal_eq_closure] at hu
  exact sub_eq_zero.mp (show P u - u = 0 from lt hu)

/-- Pairwise common-range exactness implies that every single active
projection is spanned by its own list, almost everywhere. -/
theorem full_lists [SecondCountableTopology U] {X : Type} [MeasurableSpace X]
    {μ : Measure X} (P : X → U →L[ℂ] U) (S : X → Set U)
    (hp : ∀ᵐ i ∂μ, (P i)† = P i ∧ P i ∘L P i = P i)
    (ha : ∀ᵐ i ∂μ, ∀ u ∈ S i, P i u = u)
    (hc : ∀ᵐ i ∂μ, ∀ᵐ j ∂μ, ∀ u, P i (P j u) ∈ lineSpan (S i ∩ S j)) :
    ∀ᵐ i ∂μ, ∀ u, P i u = u ↔ u ∈ lineSpan (S i) := by
  have hq : ∀ᵐ i ∂μ, (lineProj (S i))† = lineProj (S i) ∧
      P i ∘L lineProj (S i) = lineProj (S i) := by
    filter_upwards [ha] with i hi
    constructor
    · simp only [lineProj,adjoint_comp,Submodule.adjoint_orthogonalProjection,
        Submodule.adjoint_subtypeL]
    · ext u
      exact lineSpan_fix hi _ (lineProj_range _ u)
  have hs : ∀ᵐ i ∂μ, ∀ᵐ j ∂μ, lineProj (S i) ∘L (P i ∘L P j) = P i ∘L P j := by
    filter_upwards [hc] with i hi
    filter_upwards [hi] with j hj
    ext u
    exact lineProj_fixes (S i) (Submodule.orthogonal_orthogonal_monotone
      (Submodule.span_mono Set.inter_subset_left) (hj u))
  filter_upwards [local_lists hp hq hs] with i hi
  intro u
  rw [hi]
  exact ⟨fun e => e ▸ lineProj_range (S i) u, lineProj_fixes (S i)⟩

/-- The other active projection fixes a listed line exactly when that
line occurs in both tuples. Otherwise it annihilates the line. -/
theorem projection_dichotomy {P Q : U →L[ℂ] U} {S T : Set U}
    (hq : Q† = Q) (hi : Q ∘L Q = Q) (hc : P ∘L Q = Q ∘L P)
    (hs : ∀ u ∈ S, P u = u) (ht : ∀ v ∈ T, Q v = v)
    (orth : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ⟪v,u⟫ = 0)
    (shared : ∀ u, P (Q u) ∈ lineSpan (S ∩ T)) {v : U} (hv : v ∈ S) :
    (v ∈ T ∧ Q v = v) ∨ (v ∉ T ∧ Q v = 0) := by
  by_cases h : v ∈ T
  · exact .inl ⟨h,ht v h⟩
  refine .inr ⟨h,?_⟩
  have hw : Q v ∈ lineSpan (S ∩ T) := by
    have eq : P (Q v) = Q v := (DFunLike.congr_fun hc v).trans (congrArg Q (hs v hv))
    exact eq ▸ shared v
  have ho : v ∈ (Submodule.span ℂ (S ∩ T))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => exact orth v hv u hu.1 (fun e => h (e.symm ▸ hu.2))
    | zero => exact inner_zero_right _
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,zero_add]
    | smul _ _ _ hh => rw [inner_smul_right,hh,mul_zero]
  have he : ⟪v,Q v⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hw v ho
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hh := adjoint_inner_left Q (Q v) v
  rw [hq,show Q (Q v) = Q v from DFunLike.congr_fun hi v] at hh
  exact hh.trans he

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneTensor
section
/-! Completeness from matrix coefficients. A bounded bilinear contraction
can be tested on generating sets for the two input projections. This
argument works on infinite-dimensional Hilbert spaces. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem image_lines {S : Set U} {T : Set V} (A : U →L[ℂ] V)
    (h : ∀ u ∈ S, A u ∈ lineSpan T) {u : U} (hu : u ∈ lineSpan S) :
    A u ∈ lineSpan T := by
  apply (Submodule.mem_orthogonal (Submodule.span ℂ T)ᗮ _).mpr
  intro v hv
  rw [← adjoint_inner_left]
  apply (Submodule.mem_orthogonal _ _).mp hu
  rw [Submodule.mem_orthogonal']
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rw [adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).mp (h w hw) _ hv
  | zero => exact inner_zero_right _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,zero_add]
  | smul _ _ _ h₁ => rw [inner_smul_right,h₁,mul_zero]

theorem tensor_span (M : U →L[ℂ] V →L[ℂ] W) (P : U →L[ℂ] U) (Q : V →L[ℂ] V)
    (R : W →L[ℂ] W) {S : Set U} {T : Set V} {D : Set W}
    (hR : R ∘L R = R)
    (left : ∀ u v, R (M u v) = M (P u) v)
    (right : ∀ u v, R (M u v) = M u (Q v))
    (hp : ∀ u, P u ∈ lineSpan S) (hq : ∀ v, Q v ∈ lineSpan T)
    (gen : ∀ u ∈ S, ∀ v ∈ T, M u v ∈ lineSpan D)
    (ran : ∀ w, R w ∈ lineSpan (Set.range fun p : U × V => M p.1 p.2)) :
    ∀ w, R w ∈ lineSpan D := by
  have hgen : ∀ a ∈ Set.range (fun p : U × V => M p.1 p.2), R a ∈ lineSpan D := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    have hh := DFunLike.congr_fun hR (M u v)
    change R (M u v) ∈ lineSpan D
    rw [← hh,comp_apply,left u v,right]
    exact image_lines (M.flip (Q v)) (fun a ha => image_lines (M a) (gen a ha) (hq v)) (hp u)
  intro w
  have he := image_lines R hgen (ran w)
  rw [← comp_apply,hR] at he
  exact he

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactCompact
section
/-!
# A finite block inside any nonzero invariant closed subspace

On the closure of the image of a unit ball under a compact self-adjoint
operator K, the inequality ‖y‖² ≤ ‖K y‖ gives norm attainment at a
maximizer of ‖y‖. This yields an eigenvector for K² without an a priori
compact spectral decomposition.
-/
open Metric Set
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H →L[ℂ] H} {M : Submodule ℂ H}
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem compact_square_vector (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x,y⟫ = ⟪x,K y⟫) (hi : Function.Injective K)
    (hm : IsClosed (M : Set H)) (hn : M ≠ ⊥)
    (hk : ∀ x ∈ M, K x ∈ M) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y ∈ M, y ≠ 0 ∧ K (K y) = c • y := by
  let B := (M : Set H) ∩ closedBall 0 1
  let C := closure (K '' B)
  have co : IsCompact C :=
    (hc.isCompact_closure_image_closedBall (f := K.toLinearMap) 1).of_isClosed_subset
      isClosed_closure (closure_mono (image_mono inter_subset_right))
  have zB : (0 : H) ∈ B := ⟨M.zero_mem,mem_closedBall_self zero_le_one⟩
  obtain ⟨y,hy,maximal⟩ := co.exists_isMaxOn ((Set.nonempty_of_mem zB).image K).closure
    continuous_norm.continuousOn
  have ym : y ∈ M := closure_minimal (image_subset_iff.mpr fun x hx => hk x hx.1) hm hy
  have upper (x) (hx : x ∈ M) : ‖K x‖ ≤ ‖y‖ * ‖x‖ := by
    by_cases e : x = 0
    · simp [e]
    have xp : 0 < ‖x‖ := norm_pos_iff.mpr e
    let a : ℂ := (‖x‖ : ℂ)⁻¹
    have ha : ‖a‖ = ‖x‖⁻¹ := by simp [a]
    have ax : a • x ∈ B :=
      ⟨M.smul_mem _ hx, by simp [mem_closedBall,norm_smul,ha,xp.ne']⟩
    have hax : ‖K (a • x)‖ ≤ ‖y‖ := maximal (subset_closure (mem_image_of_mem K ax))
    rw [map_smul,norm_smul,ha,inv_mul_le_iff₀ xp,mul_comm] at hax
    exact hax
  have yp : 0 < ‖y‖ := by
    obtain ⟨x,hx,xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have xk : 0 < ‖K x‖ := norm_pos_iff.mpr (fun e => xne (hi (e.trans (map_zero K).symm)))
    exact pos_of_mul_pos_left (xk.trans_le (upper x hx)) (norm_nonneg x)
  have lo : ‖y‖ ^ 2 ≤ ‖K y‖ := by
    have cl : IsClosed {x | ‖x‖ ^ 2 ≤ ‖K x‖} :=
      isClosed_le (continuous_norm.pow 2) K.continuous.norm
    refine closure_minimal ?_ cl hy
    rintro _ ⟨x,⟨_,hx⟩,rfl⟩
    have bx : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
    change ‖K x‖ ^ 2 ≤ ‖K (K x)‖
    calc
      _ = ‖⟪K x,K x⟫‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖⟪x,K (K x)⟫‖ := by rw [hs]
      _ ≤ ‖x‖ * ‖K (K x)‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) bx
  have ky : ‖K y‖ = ‖y‖ ^ 2 := le_antisymm (by simpa [pow_two] using upper y ym) lo
  let c := ((‖y‖ ^ 2 : ℝ) : ℂ)
  refine ⟨c, by unfold c; exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos yp).ne', y,ym,norm_pos_iff.mp yp,?_⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  have bb := pow_le_pow_left₀ (norm_nonneg _) (upper (K y) (hk y ym)) 2
  rw [ky] at bb
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,hs,inner_self_eq_norm_sq_to_K,
    norm_smul,ky]
  change ‖K (K y)‖^2 - 2 * (c * (↑(‖y‖ ^ 2) : ℂ)^2).re + (‖c‖ * ‖y‖)^2 ≤ 0
  rw [show ‖c‖ = ‖y‖^2 by simp [c]]
  rw [show (c * (↑(‖y‖ ^ 2) : ℂ)^2).re = ‖y‖^2 * (‖y‖^2)^2 by
    unfold c; rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]]
  linarith

/-- A nonzero scalar operator cannot be compact in infinite dimension. -/
theorem compact_scalar_finite (hc : IsCompactOperator K) (hm : IsClosed (M : Set H))
    {c : ℂ} (hne : c ≠ 0) (he : ∀ x ∈ M, K x = c • x) :
    FiniteDimensional ℂ M := by
  have inv : ∀ x ∈ M, K.toLinearMap x ∈ M := by
    intro x hx
    change K x ∈ M
    rw [he x hx]
    exact M.smul_mem _ hx
  have h := (hc.restrict (f := K.toLinearMap) inv hm).smul c⁻¹
  have hi : IsCompactOperator (LinearMap.id : M →ₗ[ℂ] M) := by
    have e : c⁻¹ • (⇑(K.toLinearMap.restrict inv)) = ⇑(LinearMap.id : M →ₗ[ℂ] M) := by
      funext x
      apply Subtype.ext
      change c⁻¹ • K (x : H) = (x : H)
      rw [he x x.property,inv_smul_smul₀ hne]
    exact e ▸ h
  apply FiniteDimensional.of_isCompact_closedBall ℂ (c := (0 : M)) (r := 1) zero_lt_one
  simpa [isClosed_closedBall.closure_eq] using
    hi.isCompact_closure_image_closedBall (f := LinearMap.id (R := ℂ) (M := M)) 1

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactEigen
section
/-!
# A common eigenvector inside any invariant closed subspace

The family may be uncountable. We only require an injective compact
self-adjoint member and pairwise commutation. A minimal finite block
is obtained by minimizing the dimension of a nonzero invariant subspace.
-/
open Module Module.End
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : ι → H →L[ℂ] H} {M D : Submodule ℂ H}
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

def JointStable (A : ι → H →L[ℂ] H) (D : Submodule ℂ H) : Prop :=
  ∀ i, ∀ x ∈ D, A i x ∈ D

def JointVector (A : ι → H →L[ℂ] H) (x : H) : Prop :=
  ∀ i, ∃ c : ℂ, A i x = c • x

theorem finite_block_vector (comm : ∀ i j x, A i (A j x) = A j (A i x))
    [FiniteDimensional ℂ D] (hn : D ≠ ⊥) (stable : JointStable A D) :
    ∃ x ∈ D, x ≠ 0 ∧ JointVector A x := by
  classical
  let P := fun d : ℕ => ∃ E : Submodule ℂ H, E ≤ D ∧ E ≠ ⊥ ∧ JointStable A E ∧ finrank ℂ E = d
  have existsP : ∃ d, P d := ⟨_,D,le_rfl,hn,stable,rfl⟩
  obtain ⟨E,le,en,st,dim⟩ := Nat.find_spec existsP
  haveI : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le le
  haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr en
  obtain ⟨x,hx,xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot en
  refine ⟨x,le hx,xne,fun i => ?_⟩
  let L : E →ₗ[ℂ] E := (A i).toLinearMap.restrict (st i)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
  let F := E ⊓ eigenspace (A i).toLinearMap c
  have fe : F ≤ E := inf_le_left
  have fn : F ≠ ⊥ := by
    have wm : (w : H) ∈ F := ⟨w.property,mem_eigenspace_iff.mpr
      (congrArg (fun t : E => (t : H)) hw.apply_eq_smul)⟩
    intro h
    rw [h,Submodule.mem_bot] at wm
    exact hw.2 (Subtype.ext wm)
  have fs : JointStable A F := by
    rintro j v ⟨h1,h2⟩
    have hv : A i v = c • v := mem_eigenspace_iff.mp h2
    refine ⟨st j v h1,mem_eigenspace_iff.mpr ?_⟩
    change A i (A j v) = c • A j v
    rw [comm,hv,map_smul]
  have min : finrank ℂ E ≤ finrank ℂ F :=
    dim.trans_le (Nat.find_min' existsP ⟨F,fe.trans le,fn,fs,rfl⟩)
  have eq : F = E := Submodule.eq_of_le_of_finrank_le fe min
  have xf : x ∈ F := eq.symm ▸ hx
  exact ⟨c,mem_eigenspace_iff.mp xf.2⟩

theorem compact_common_vector (comm : ∀ i j x, A i (A j x) = A j (A i x))
    (k : ι) (hc : IsCompactOperator (A k)) (hs : ∀ x y, ⟪A k x,y⟫ = ⟪x,A k y⟫)
    (hi : Function.Injective (A k)) (hm : IsClosed (M : Set H)) (hn : M ≠ ⊥)
    (stable : JointStable A M) : ∃ x ∈ M, x ≠ 0 ∧ JointVector A x := by
  obtain ⟨c,hc0,y,ym,yn,ye⟩ := compact_square_vector hc hs hi hm hn (stable k)
  let L := (A k).comp (A k)
  let D := M ⊓ eigenspace L.toLinearMap c
  have eq (v) : v ∈ D ↔ v ∈ M ∧ L v = c • v :=
    and_congr_right fun _ => mem_eigenspace_iff
  have closed : IsClosed (D : Set H) := by
    have e : (D : Set H) = (M : Set H) ∩ {v | L v = c • v} := Set.ext eq
    rw [e]
    exact hm.inter (isClosed_eq L.continuous (continuous_const.smul continuous_id))
  haveI : FiniteDimensional ℂ D :=
    compact_scalar_finite (K := L) (hc.clm_comp (A k)) closed hc0
      (fun v hv => ((eq v).mp hv).2)
  have dn : D ≠ ⊥ := by
    intro h
    have hy := (eq y).mpr ⟨ym,ye⟩
    rw [h,Submodule.mem_bot] at hy
    exact yn hy
  have ds : JointStable A D := by
    intro j v hv
    obtain ⟨vm,ve⟩ := (eq v).mp hv
    refine (eq _).mpr ⟨stable j v vm,?_⟩
    change A k (A k (A j v)) = c • A j v
    change A k (A k v) = c • v at ve
    rw [comm k j v,comm k j,ve,map_smul]
  obtain ⟨x,hx,xn,jx⟩ := finite_block_vector comm dn ds
  exact ⟨x,hx.1,xn,jx⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactBasis
section
/-!
# Simultaneous diagonalization on the common Hilbert space

The commuting operators may form an arbitrary family of isometries.
It is enough to exhibit an injective compact self-adjoint operator in
their commutant. Neither finite-dimensionality nor an eigenbasis is an
input.
-/

open Set Submodule
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

private theorem maximal_joint (A : ι → H →L[ℂ] H) :
    ∃ s : Set H, Orthonormal ℂ (Subtype.val : s → H) ∧
      (∀ x ∈ s, JointVector A x) ∧
      ∀ t ⊇ s, Orthonormal ℂ (Subtype.val : t → H) → (∀ x ∈ t, JointVector A x) → t = s := by
  let P := {s : Set H | Orthonormal ℂ (Subtype.val : s → H) ∧ ∀ x ∈ s, JointVector A x}
  have emp : (∅ : Set H) ∈ P := ⟨orthonormal_empty ℂ H, by simp⟩
  have h := zorn_subset_nonempty P ?_ _ emp
  · obtain ⟨s,hs⟩ := h
    exact ⟨s,hs.2.1.1,hs.2.1.2,fun t ht ho hj => hs.2.eq_of_ge ⟨ho,hj⟩ ht⟩
  · intro c hc cc _
    refine ⟨⋃₀ c,⟨orthonormal_sUnion_of_directed cc.directedOn (fun t ht => (hc ht).1),?_⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    rintro x ⟨t,ht,hx⟩
    exact (hc ht).2 x hx

private theorem diagonalize_aux [CompleteSpace H] {A : ι → H →L[ℂ] H}
    (comm : ∀ i j x, A i (A j x) = A j (A i x))
    (k : ι) (hc : IsCompactOperator (A k)) (hs : ∀ x y, ⟪A k x,y⟫ = ⟪x,A k y⟫)
    (hi : Function.Injective (A k))
    (orth : ∀ i v x, ‖v‖ = 1 → JointVector A v → ⟪v,x⟫ = 0 → ⟪v,A i x⟫ = 0) :
    ∃ (J : Type) (b : HilbertBasis J ℂ H), ∀ j, JointVector A (b j) := by
  classical
  obtain ⟨s,ho,hj,hmax⟩ := maximal_joint A
  let M := (span ℂ s)ᗮ
  have stable : JointStable A M := by
    intro i x hx
    apply (mem_orthogonal _ _).mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem v hv => exact orth i v x (ho.1 ⟨v,hv⟩) (hj v hv) (hx v (subset_span hv))
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul _ _ _ he => rw [inner_smul_left,he,mul_zero]
  have bot : M = ⊥ := by
    by_contra hn
    obtain ⟨v,hv,vn,jv⟩ := compact_common_vector comm k hc hs hi
      (span ℂ s).isClosed_orthogonal hn stable
    let a := (‖v‖ : ℂ)⁻¹
    let w := a • v
    have wn : ‖w‖ = 1 := by simp [w,a,norm_smul,vn]
    have wm : w ∈ M := M.smul_mem a hv
    have wj : JointVector A w := by
      intro i
      obtain ⟨c,hc⟩ := jv i
      exact ⟨c,by unfold w; rw [map_smul,hc,smul_comm]⟩
    have ws : w ∉ s := by
      intro e
      have hw := wm w (subset_span e)
      rw [inner_self_eq_zero.mp hw,norm_zero] at wn
      exact zero_ne_one wn
    have ins : Orthonormal ℂ (Subtype.val : ↥(insert w s : Set H) → H) := by
      apply orthonormal_subtype_iff_ite.mpr
      rintro x (rfl|hx) y (rfl|hy)
      · simp [inner_self_eq_norm_sq_to_K,wn]
      · rw [if_neg (by rintro rfl; contradiction),inner_eq_zero_symm]
        exact wm y (subset_span hy)
      · rw [if_neg (by rintro rfl; contradiction)]
        exact wm x (subset_span hx)
      · exact orthonormal_subtype_iff_ite.mp ho x hx y hy
    exact (ne_insert_of_not_mem s ws).symm
      (hmax _ (subset_insert w s) ins (by rintro x (rfl|hx); exact wj; exact hj x hx))
  have bot' : (span ℂ (range (Subtype.val : s → H)))ᗮ = ⊥ := by simpa using bot
  refine ⟨s,HilbertBasis.mkOfOrthogonalEqBot ho bot',?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun j => hj _ j.property

/-- Simultaneous diagonalization for the unitaries of the grouped square.
In fact preservation of inner products suffices. -/
theorem diagonalize_isometries [CompleteSpace H] (U : ι → H →L[ℂ] H)
    (isom : ∀ i x y, ⟪U i x,U i y⟫ = ⟪x,y⟫)
    (comm : ∀ i j x, U i (U j x) = U j (U i x))
    (K : H →L[ℂ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x,y⟫ = ⟪x,K y⟫) (hi : Function.Injective K)
    (hK : ∀ i x, K (U i x) = U i (K x)) :
    ∃ (J : Type) (b : HilbertBasis J ℂ H),
      ∀ i j, ∃ c : ℂ, ‖c‖ = 1 ∧ U i (b j) = c • b j := by
  let A : Option ι → H →L[ℂ] H := (Option.elim · K U)
  have cA : ∀ i j x, A i (A j x) = A j (A i x) := by
    rintro (_|i) (_|j) x
    · rfl
    · exact hK j x
    · exact (hK i x).symm
    · exact comm i j x
  have unit (i : ι) (w : H) (hw : ‖w‖ = 1) {c : ℂ} (e : U i w = c • w) : ‖c‖ = 1 := by
    have eq := isom i w w
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,e,norm_smul,hw,mul_one] at eq
    have hn : ‖c‖ ^ 2 = (1 : ℝ) ^ 2 := by exact_mod_cast eq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn
  have orth : ∀ i v x, ‖v‖ = 1 → JointVector A v → ⟪v,x⟫ = 0 → ⟪v,A i x⟫ = 0 := by
    rintro i v x hv jv hx
    obtain ⟨c,e⟩ := jv i
    cases i with
    | none =>
      change K v = c • v at e
      change ⟪v,K x⟫ = 0
      rw [← hs,e,inner_smul_left,hx,mul_zero]
    | some i =>
      change U i v = c • v at e
      have cn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [unit i v hv e]; exact one_ne_zero)
      have eq := isom i v x
      rw [e,inner_smul_left,hx] at eq
      exact (mul_eq_zero.mp eq).resolve_left ((map_ne_zero _).mpr cn)
  obtain ⟨J,b,jb⟩ := diagonalize_aux cA none hc hs hi orth
  refine ⟨J,b,fun i j => ?_⟩
  obtain ⟨c,e⟩ := jb j (some i)
  exact ⟨c,unit i _ (b.orthonormal.1 j) e,e⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactMoment
section
/-!
# A compact operator in the commutant from a stationary law

For a probability law supported in the unit ball, integrate the
rank-one operators x ↦ ⟪w,x⟫ w. The operator is compact, and has zero
kernel if no nonzero vector is orthogonal to almost every sample.
-/

open MeasureTheory Filter ContinuousLinearMap Metric
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

def dyad (w : H) : H →L[ℂ] H := (innerSL ℂ w).smulRight w

theorem dyad_continuous : Continuous (dyad (H := H)) :=
  ((smulRightL ℂ H H).continuous.comp (innerSL ℂ (E := H)).continuous).clm_apply continuous_id

theorem dyad_compact (w : H) : IsCompactOperator (dyad w) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (dyad w).toLinearMap zero_lt_one).mpr
  refine ⟨(fun c : ℂ => c • w) '' closedBall 0 ‖w‖,
    (isCompact_closedBall _ _).image (continuous_id.smul continuous_const),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟪w,x⟫,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {ρ : Measure H} [IsProbabilityMeasure ρ]

theorem dyad_integrable (hb : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1) : Integrable dyad ρ := by
  have hm : AEStronglyMeasurable (dyad (H := H)) ρ :=
    dyad_continuous.comp_aestronglyMeasurable aestronglyMeasurable_id
  refine (integrable_const (1 : ℝ)).mono' hm ?_
  filter_upwards [hb] with w hw
  change ‖dyad w‖ ≤ (1:ℝ)
  rw [dyad,norm_smulRight_apply,innerSL_apply_norm]
  exact mul_le_one₀ hw (norm_nonneg _) hw

variable [CompleteSpace H]

theorem moment_compact (hb : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1) :
    IsCompactOperator ((∫ w, dyad w ∂ρ) : H →L[ℂ] H) := by
  have cv : Convex ℝ {L : H →L[ℂ] H | IsCompactOperator L} := by
    intro L hL R hR a b _ _ _
    exact ((show IsCompactOperator L from hL).smul a).add
      ((show IsCompactOperator R from hR).smul b)
  exact cv.integral_mem isClosed_setOf_isCompactOperator
    (Eventually.of_forall fun w => dyad_compact w) (dyad_integrable hb)

theorem moment_inner (hb : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1) (x y : H) :
    ⟪x,(∫ w, dyad w ∂ρ) y⟫ = ∫ w, ⟪w,y⟫ * ⟪x,w⟫ ∂ρ := by
  have h := dyad_integrable hb
  rw [ContinuousLinearMap.integral_apply h,← integral_inner (h.apply_continuousLinearMap y)]
  exact integral_congr_ae (Eventually.of_forall fun w => inner_smul_right _ _ _)

theorem moment_symmetric (hb : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1) (x y : H) :
    ⟪(∫ w, dyad w ∂ρ) x,y⟫ = ⟪x,(∫ w, dyad w ∂ρ) y⟫ := by
  rw [← inner_conj_symm,moment_inner hb,moment_inner hb,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp only [map_mul,inner_conj_symm,mul_comm]

theorem moment_injective (hb : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1)
    (detect : ∀ x, (∀ᵐ w ∂ρ, ⟪w,x⟫ = 0) → x = 0) :
    Function.Injective ((∫ w, dyad w ∂ρ) : H →L[ℂ] H) := by
  suffices ∀ x, (∫ w, dyad w ∂ρ) x = 0 → x = 0 by
    intro x y e
    exact sub_eq_zero.mp (this _ (by rw [map_sub,e,sub_self]))
  intro x hx
  have small : Integrable (fun w => ‖⟪w,x⟫‖^2) ρ := by
    refine (integrable_const (‖x‖^2)).mono'
      ((continuous_id.inner continuous_const).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)) _
  have hz : (∫ w, ‖⟪w,x⟫‖^2 ∂ρ) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← integral_complex_ofReal]
    have e := moment_inner hb x x
    rw [hx,inner_zero_right] at e
    refine (integral_congr_ae ?_).trans e.symm
    exact Eventually.of_forall fun w => by
      change (↑(‖⟪w,x⟫‖^2) : ℂ) = ⟪w,x⟫ * ⟪x,w⟫
      rw [← inner_conj_symm x w,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply detect
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) small).mp hz] with w hw
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw)

theorem moment_commutes (hb : ∀ᵐ w ∂ρ, ‖w‖ ≤ 1) (U : H →L[ℂ] H)
    (isom : ∀ x y, ⟪U x,U y⟫ = ⟪x,y⟫) (inv : MeasurePreserving U ρ ρ) (x : H) :
    (∫ w, dyad w ∂ρ) (U x) = U ((∫ w, dyad w ∂ρ) x) := by
  have h := dyad_integrable hb
  rw [ContinuousLinearMap.integral_apply h,ContinuousLinearMap.integral_apply h,
    ← U.integral_comp_comm (h.apply_continuousLinearMap x)]
  have e := integral_map inv.measurable.aemeasurable
    (f := fun w => dyad w (U x)) (by rw [inv.map_eq]; exact
      (h.apply_continuousLinearMap (U x)).aestronglyMeasurable)
  rw [inv.map_eq] at e
  refine e.trans (integral_congr_ae ?_)
  refine Eventually.of_forall fun w => ?_
  change ⟪U w,U x⟫ • U w = U (⟪w,x⟫ • w)
  rw [isom,map_smul]

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactInvariant
section
/-!
# From invariance in distribution to simultaneous diagonalization

A stationary law of unitaries is only tested on fixed vectors. A
geometric mixture of the images of a normalized dense sequence supplies
a bounded stationary vector with total support. Its second moment gives
the needed compact operator. No choice of a basis depending measurably
on the square parameters is made here.
-/
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι H Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem stationary_vectors (U : ι → H →L[ℂ] H) (V : Ω → H ≃ₗᵢ[ℂ] H)
    (mv : ∀ x, Measurable fun ω => V ω x)
    (inv : ∀ i x, ν.map (fun ω => U i (V ω x)) = ν.map (fun ω => V ω x)) :
    ∃ ρ : Measure H, IsProbabilityMeasure ρ ∧ (∀ᵐ w ∂ρ, ‖w‖ ≤ 1) ∧
      (∀ x, (∀ᵐ w ∂ρ, ⟪w,x⟫ = 0) → x = 0) ∧ (∀ i, MeasurePreserving (U i) ρ ρ) := by
  let d := denseSeq H
  let a := fun n => (↑(1 + ‖d n‖) : ℂ)⁻¹
  let y := fun n => a n • d n
  let ξ := fun n => ν.map (fun ω => V ω (y n))
  let p := fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / 2 / 2 ^ n)
  have pp (n) : p n ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let ρ := Measure.sum fun n : ℕ => p n • ξ n
  refine ⟨ρ,⟨?_⟩,?_,?_,?_⟩
  · have e (n) : (p n • ξ n) Set.univ = p n := by
      rw [Measure.smul_apply,smul_eq_mul,show ξ n Set.univ = 1 from
        (isProbabilityMeasure_map (mv (y n)).aemeasurable).measure_univ,mul_one]
    rw [show ρ Set.univ = _ from Measure.sum_apply _ MeasurableSet.univ]
    simp only [e,p]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two' 1),
      tsum_geometric_two',ENNReal.ofReal_one]
  · apply Measure.ae_sum_iff.mpr
    intro n
    apply (Measure.ae_smul_measure_iff (pp n)).mpr
    apply (ae_map_iff (mv (y n)).aemeasurable (measurableSet_le measurable_norm
      measurable_const)).mpr
    refine Eventually.of_forall fun ω => ?_
    rw [(V ω).norm_map]
    have pos : 0 < 1 + ‖d n‖ := by positivity
    unfold y a
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le,inv_mul_le_iff₀ pos]
    linarith
  · intro x hx
    have alln (n) : ∀ᵐ ω ∂ν, ⟪V ω (y n),x⟫ = 0 :=
      ae_of_ae_map (mv (y n)).aemeasurable
        ((Measure.ae_smul_measure_iff (pp n)).mp (Measure.ae_sum_iff.mp hx n))
    obtain ⟨ω,hω⟩ := (ae_all_iff.mpr alln).exists
    have e : (fun t => ⟪V ω t,x⟫) = fun _ => (0 : ℂ) := by
      apply (denseRange_denseSeq H).equalizer ((V ω).continuous.inner continuous_const)
        continuous_const
      funext n
      have h := hω n
      unfold y at h
      rw [map_smul,inner_smul_left] at h
      have an : a n ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr an)
    have eq := congrFun e ((V ω).symm x)
    simpa using eq
  · intro i
    refine ⟨(U i).continuous.measurable,?_⟩
    unfold ρ
    rw [Measure.map_sum (U i).continuous.measurable.aemeasurable]
    congr 1
    funext n
    rw [Measure.map_smul]
    unfold ξ
    rw [Measure.map_map (U i).continuous.measurable (mv _),Function.comp_def,inv]

/-- The simultaneous diagonalization used in Appendix A, step 3. The
invariance input is the equality of the laws of Uᵢ V x and V x for
each fixed x, which follows from invariance of the unitary law. -/
theorem diagonalize_stationary [CompleteSpace H] (U : ι → H →L[ℂ] H)
    (isom : ∀ i x y, ⟪U i x,U i y⟫ = ⟪x,y⟫)
    (comm : ∀ i j x, U i (U j x) = U j (U i x))
    (V : Ω → H ≃ₗᵢ[ℂ] H) (mv : ∀ x, Measurable fun ω => V ω x)
    (inv : ∀ i x, ν.map (fun ω => U i (V ω x)) = ν.map (fun ω => V ω x)) :
    ∃ (J : Type) (b : HilbertBasis J ℂ H),
      ∀ i j, ∃ c : ℂ, ‖c‖ = 1 ∧ U i (b j) = c • b j := by
  obtain ⟨ρ,hρ,hb,det,mp⟩ := stationary_vectors U V mv inv
  exact diagonalize_isometries U isom comm _ (moment_compact hb) (moment_symmetric hb)
    (moment_injective hb det) (fun i => moment_commutes hb (U i) (isom i) (mp i))

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactContractions
section
/-!
# Completeness from matrix coefficients after diagonalization

A coordinate coefficient with a fixed first vector is a continuous
linear map of its second vector. Approximate the latter in a Hilbert
basis. This avoids interchanging the diagonal series with conditioning.
-/

open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {Ω J H X Y Z : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Representatives of vectors in a Hilbert function space, pulled
back to the fixed square. Only scalar linearity and reflection of
almost-everywhere equality are used. -/
structure Realizes (ν : Measure Ω) (eval : X → Ω → ℂ) : Prop where
  smul : ∀ c : ℂ, ∀ x, ∀ᵐ ω ∂ν, eval (c • x) ω = c * eval x ω
  ext : ∀ x y, (∀ᵐ ω ∂ν, eval x ω = eval y ω) → x = y

/-- Coefficients of a unitary family, with arbitrary fixed first
vector. The second variable ranges over the full Hilbert space. -/
def slices (ν : Measure Ω) (eval : X → Ω → ℂ) (A : Ω → H →L[ℂ] H) : Set X :=
  {x | ∃ (a : H) (M : H →L[ℂ] X) (u : H), x = M u ∧
    ∀ v, ∀ᵐ ω ∂ν, eval (M v) ω = ⟪a,A ω v⟫}

omit [CompleteSpace X] in
private theorem closed_span_trans {s t : Set X} (h : ∀ x ∈ s, x ∈ lineSpan t) :
    lineSpan s ≤ lineSpan t := by
  have inc : Submodule.span ℂ s ≤ lineSpan t := Submodule.span_le.mpr h
  have k := Submodule.orthogonal_orthogonal_monotone inc
  exact k.trans (Submodule.orthogonal_le ((Submodule.span ℂ t)ᗮ.le_orthogonal_orthogonal))

/-- Matrix coefficient spaces are spanned by the diagonal entries.
No summability or completeness assertion about those entries is assumed. -/
theorem coefficient_span (b : HilbertBasis J ℂ H)
    (A : Ω → H →L[ℂ] H) (eval : X → Ω → ℂ) (r : Realizes ν eval)
    (χ : J → X)
    (diag : ∀ j, ∀ᵐ ω ∂ν, A ω (b j) = eval (χ j) ω • b j) :
    lineSpan (slices ν eval A) ≤ lineSpan (Set.range χ) := by
  apply closed_span_trans
  rintro _ ⟨a,M,u,rfl,eq⟩
  apply image_lines M (S := Set.range b)
  · rintro _ ⟨j,rfl⟩
    have e : M (b j) = ⟪a,b j⟫ • χ j := by
      apply r.ext
      filter_upwards [eq (b j),diag j,r.smul ⟪a,b j⟫ (χ j)] with ω hω dω sω
      rw [hω,dω,inner_smul_right,sω,mul_comm]
    rw [e]
    exact (lineSpan _).smul_mem _ ((Submodule.span ℂ (Set.range χ)).le_orthogonal_orthogonal
      (Submodule.subset_span (Set.mem_range_self j)))
  · rw [lineSpan,Submodule.orthogonal_orthogonal_eq_closure,b.dense_span]
    exact Submodule.mem_top

omit [CompleteSpace Z] in
/-- Test the relevant conditional expectation against any vector of
the target space. Pair independence of the second input and the target
gives a scalar multiple of the common diagonal entry. -/
theorem diagonal_contract [IsProbabilityMeasure ν]
    {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
    {s : Ω → S} {t : Ω → T} (ms : Measurable s) (mt : Measurable t)
    (ind : ν.map (fun ω => (s ω,t ω)) = (ν.map s).prod (ν.map t))
    {h : S → ℂ} {a b : T → ℂ} {g : Ω → ℂ}
    (mh : Measurable h) (ma : Measurable a) (mb : Measurable b)
    (id' : ∀ᵐ ω ∂ν, g ω = h (s ω) * a (t ω))
    {p : Z → S → ℂ} (mp : ∀ z, Measurable (p z)) {w v : Z}
    (hw : ∀ z, ⟪z,w⟫ = ∫ ω, conj (p z (s ω)) * h (s ω) ∂ν)
    (hv : ∀ z, ⟪z,v⟫ = ∫ ω, conj (p z (s ω)) * (g ω * b (t ω)) ∂ν) :
    v = (∫ ω, a (t ω) * b (t ω) ∂ν) • w := by
  haveI : IsProbabilityMeasure (ν.map s) := isProbabilityMeasure_map ms.aemeasurable
  haveI : IsProbabilityMeasure (ν.map t) := isProbabilityMeasure_map mt.aemeasurable
  apply ext_inner_left ℂ
  intro z
  let f := fun u => conj (p z u) * h u
  let k := fun y => a y * b y
  have mf : Measurable f := (Complex.conjCLE.continuous.measurable.comp (mp z)).mul mh
  have mk : Measurable k := ma.mul mb
  rw [hv,inner_smul_right,hw,mul_comm]
  have e : (∫ ω, f (s ω) * k (t ω) ∂ν) = (∫ ω, f (s ω) ∂ν) * ∫ ω, k (t ω) ∂ν := by
    have meas : Measurable (fun q : S × T => f q.1 * k q.2) :=
      (mf.comp measurable_fst).mul (mk.comp measurable_snd)
    have law := integral_map (μ := ν) (ms.prodMk mt).aemeasurable meas.aestronglyMeasurable
    rw [ind,integral_prod_mul,integral_map ms.aemeasurable mf.aestronglyMeasurable,
      integral_map mt.aemeasurable mk.aestronglyMeasurable] at law
    exact law.symm
  refine (integral_congr_ae ?_).trans e
  filter_upwards [id'] with ω hω
  simp only [hω,f,k,mul_assoc]

/-- A two-stage contraction. The two source projections are generated
by matrix coefficients, and the common target is generated by the
unrestricted conditional contractions. -/
theorem grouped_contraction_span (b : HilbertBasis J ℂ H)
    {A B : Ω → H →L[ℂ] H} {fx : X → Ω → ℂ} {fy : Y → Ω → ℂ}
    (rx : Realizes ν fx) (ry : Realizes ν fy) {χ : J → X} {ψ : J → Y} {θ : J → Z}
    (dx : ∀ j, ∀ᵐ ω ∂ν, A ω (b j) = fx (χ j) ω • b j)
    (dy : ∀ j, ∀ᵐ ω ∂ν, B ω (b j) = fy (ψ j) ω • b j)
    (M : X →L[ℂ] Y →L[ℂ] Z) (P : X →L[ℂ] X) (Q : Y →L[ℂ] Y) (R : Z →L[ℂ] Z)
    (idem : R ∘L R = R)
    (left : ∀ x y, R (M x y) = M (P x) y)
    (right : ∀ x y, R (M x y) = M x (Q y))
    (xp : ∀ x, P x ∈ lineSpan (slices ν fx A))
    (yp : ∀ y, Q y ∈ lineSpan (slices ν fy B))
    (gen : ∀ i j, ∃ c : ℂ, M (χ i) (ψ j) = c • θ i)
    (ran : ∀ z, R z ∈ lineSpan (Set.range fun p : X × Y => M p.1 p.2)) :
    ∀ z, R z ∈ lineSpan (Set.range θ) := by
  refine tensor_span M P Q R idem left right
    (fun x => coefficient_span b A fx rx χ dx (xp x))
    (fun y => coefficient_span b B fy ry ψ dy (yp y)) ?_ ran
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  obtain ⟨c,e⟩ := gen i j
  rw [e]
  exact (lineSpan _).smul_mem _ ((Submodule.span ℂ (Set.range θ)).le_orthogonal_orthogonal
    (Submodule.subset_span (Set.mem_range_self i)))

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactProduct
section
/-!
# Removing singleton splits of a product marginal

A common cell is kept fixed. Its complement has product law. If its
unimodular generator factors across every singleton/complement split,
the very same singleton factors give one simultaneous exact tuple.

Rather than construct commuting tensor projections we interpolate
between two independent complement samples. Each intermediate sample
again has product law, so we never specialize an almost-sure identity
to a prescribed point.
-/

open MeasureTheory Filter Finset
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

section Resampling
variable [DecidableEq ι]

/-- Replace the coordinates in a finite subset by a fresh independent draw. -/
def redraw (s : Finset ι) (p : (∀ i, X i) × (∀ i, X i)) (j : ι) : X j :=
  if j ∈ s then p.2 j else p.1 j

theorem redraw_preserving (s : Finset ι) :
    MeasurePreserving (redraw (X := X) s) ((Measure.pi μ).prod (Measure.pi μ))
      (Measure.pi μ) := by
  have hm : Measurable (redraw (X := X) s) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ s
    · simp only [redraw, if_pos hi]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [redraw, if_neg hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  let left := fun i => if i ∈ s then (Set.univ : Set (X i)) else t i
  let right := fun i => if i ∈ s then t i else (Set.univ : Set (X i))
  have e : (redraw s) ⁻¹' Set.univ.pi t = (Set.univ.pi left) ×ˢ (Set.univ.pi right) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,forall_const]
    rw [← forall_and]
    exact forall_congr' fun i => by by_cases hi : i ∈ s <;> simp [redraw,left,right,hi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht),e,Measure.prod_prod,Measure.pi_pi,
    Measure.pi_pi,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [left,right,hi]

end Resampling

/-- A property of functions, without any measurability assumption on the
function. The single full-measure set may be the intersection of finitely
many conull sets witnessing the separate factorizations. -/
theorem constant_of_coordinate_invariance {A : Type} (f : (∀ i, X i) → A)
    {Good : (∀ i, X i) → Prop} (hg : ∀ᵐ x ∂Measure.pi μ, Good x)
    (h : ∀ i : ι, ∀ x y, Good x → Good y → (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ∃ c, ∀ᵐ x ∂Measure.pi μ, f x = c := by
  classical
  have step (s : Finset ι) :
      ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ), f (redraw s p) = f p.1 := by
    induction s using Finset.induction_on with
    | empty =>
      exact Eventually.of_forall fun p => congrArg f (funext fun j => by simp [redraw])
    | @insert i s _ ih =>
      filter_upwards [ih, (redraw_preserving μ s).quasiMeasurePreserving.ae hg,
        (redraw_preserving μ (insert i s)).quasiMeasurePreserving.ae hg] with p hp hs hi
      exact (h i _ _ hi hs (fun j hj => by simp [redraw,hj])).trans hp
  have both : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ), f p.2 = f p.1 := by
    filter_upwards [step univ] with p hp
    rw [show redraw univ p = p.2 from funext fun j => by simp [redraw]] at hp
    exact hp
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod both).exists
  exact ⟨f x,hx⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {r : Ω → (∀ i, X i)} {u : Ω → ℂ}

/-- The singled-out factor has one unimodular partner at each other
coordinate. The partner of the remaining group may depend on the split. -/
def SingletonSplit (ν : Measure Ω) (r : Ω → (∀ i, X i)) (u : Ω → ℂ) (i : ι) : Prop :=
  ∃ (a : X i → ℂ) (b : (∀ j, X j) → ℂ),
    Measurable a ∧ (∀ t, ‖a t‖ = 1) ∧ Measurable b ∧ (∀ x, ‖b x‖ = 1) ∧
    (∀ x y, (∀ j, j ≠ i → x j = y j) → b x = b y) ∧
    ∀ᵐ ω ∂ν, u ω = a (r ω i) * b (r ω)

/-- The isolated generator is the product of one partner per coordinate
times a phase. Equivalently, adjoining its conjugate gives an exact tuple. -/
def FullTuple (ν : Measure Ω) (r : Ω → (∀ i, X i)) (u : Ω → ℂ) : Prop :=
  ∃ (a : ∀ i, X i → ℂ) (c : ℂ), (∀ i, Measurable (a i)) ∧
    (∀ i t, ‖a i t‖ = 1) ∧ ‖c‖ = 1 ∧
    ∀ᵐ ω ∂ν, u ω = c * ∏ i, a i (r ω i)

/-- Removing the grouping in one direction of a square. Only the law of
the other coordinates must be product. No independence of the isolated
coordinate from the full complement is assumed. -/
theorem ungroup_exact [Nonempty ι] (hr : MeasurePreserving r ν (Measure.pi μ))
    (hu : ∀ᵐ ω ∂ν, ‖u ω‖ = 1) (hs : ∀ i, SingletonSplit ν r u i) :
    FullTuple ν r u := by
  classical
  unfold SingletonSplit at hs
  choose a b ma ua mb _ub ib eq using hs
  let f := fun (i : ι) (x : ∀ j, X j) => a i (x i) * b i x
  have mf (i : ι) : Measurable (f i) := ((ma i).comp (measurable_pi_apply i)).mul (mb i)
  let k := Classical.arbitrary ι
  have same (i : ι) : ∀ᵐ x ∂Measure.pi μ, f k x = f i x := by
    rw [← hr.map_eq]
    apply (ae_map_iff hr.measurable.aemeasurable (measurableSet_eq_fun (mf k) (mf i))).mpr
    filter_upwards [eq k,eq i] with ω hk hi
    exact hk.symm.trans hi
  let D := fun x : ∀ i, X i => ∏ i, a i (x i)
  have normD (x) : ‖D x‖ = 1 := by simp [D,norm_prod,ua]
  have nz (x) : D x ≠ 0 := norm_ne_zero_iff.mp (by rw [normD]; exact one_ne_zero)
  have hg : ∀ᵐ x ∂Measure.pi μ, ∀ i, f k x = f i x := ae_all_iff.mpr same
  obtain ⟨c,hc⟩ := constant_of_coordinate_invariance μ (fun x => f k x / D x) hg (by
    intro i x y hx hy he
    change f k x / D x = f k y / D y
    rw [hx i,hy i,div_eq_div_iff (nz x) (nz y)]
    have ep : (∏ j ∈ univ.erase i, a j (x j)) = ∏ j ∈ univ.erase i, a j (y j) :=
      prod_congr rfl fun j hj => congrArg (a j) (he j (mem_erase.mp hj).1)
    unfold D f
    rw [← mul_prod_erase _ (fun j => a j (x j)) (mem_univ i),
        ← mul_prod_erase _ (fun j => a j (y j)) (mem_univ i),ep,ib i x y he]
    ac_rfl)
  have hω : ∀ᵐ ω ∂ν, u ω = c * D (r ω) := by
    filter_upwards [eq k,hr.quasiMeasurePreserving.ae hc] with ω hω hd
    exact hω.trans ((div_eq_iff (nz (r ω))).mp hd)
  refine ⟨a,c,ma,ua,?_,hω⟩
  obtain ⟨ω,h1,h2⟩ := (hu.and hω).exists
  rw [h2,norm_mul,normD,mul_one] at h1
  exact h1

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactPhase
section
/-!
# Uniqueness across two groupings

The isolated coordinate is represented by z, all other coordinates by r.
The pair-marginal hypotheses below are tests of the actual law. They do
not assume that any two grouped lists are orthogonal or even comparable.
-/
open MeasureTheory Filter Finset
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {X : ι → Type} [∀ i, MeasurableSpace (X i)]
  {ν : Measure Ω} {r : Ω → (∀ i, X i)} {z : Ω → Z}

/-- Independence of the isolated cell and all coordinates other than i,
for each i. The complement can be tested on its original product space. -/
def ProperMarginals (ν : Measure Ω) (z : Ω → Z) (r : Ω → (∀ i, X i)) : Prop :=
  ∀ i : ι, ∀ g : Z → ℂ, ∀ h : (∀ j, X j) → ℂ, Measurable g → Measurable h →
    (∀ x y, (∀ j, j ≠ i → x j = y j) → h x = h y) →
    (∫ ω, g (z ω) * h (r ω) ∂ν) = (∫ ω, g (z ω) ∂ν) * ∫ ω, h (r ω) ∂ν

private theorem change_law {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {ρ : Measure α} {σ : Measure β} (hf : MeasurePreserving f ρ σ)
    {g : β → ℂ} (hg : Measurable g) :
    (∫ x, g (f x) ∂ρ) = ∫ y, g y ∂σ := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm

variable [Fintype ι] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Independence of one coordinate and the rest, using resampling. -/
theorem product_split (hr : MeasurePreserving r ν (Measure.pi μ))
    (i : ι) {a : X i → ℂ} {b : (∀ j, X j) → ℂ}
    (ma : Measurable a) (mb : Measurable b)
    (ib : ∀ x y, (∀ j, j ≠ i → x j = y j) → b x = b y) :
    (∫ ω, a (r ω i) * b (r ω) ∂ν) =
      (∫ ω, a (r ω i) ∂ν) * ∫ ω, b (r ω) ∂ν := by
  classical
  have ha : Measurable (fun x : ∀ j, X j => a (x i)) := ma.comp (measurable_pi_apply i)
  have hab : Measurable (fun x : ∀ j, X j => a (x i) * b x) := ha.mul mb
  rw [change_law hr hab,change_law hr ha,change_law hr mb,mul_comm,
    ← integral_prod_mul b (fun x : ∀ j, X j => a (x i)),
    ← change_law (redraw_preserving μ {i}) hab]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  have h := ib (redraw {i} p) p.1 (fun j hj => by simp [redraw,hj])
  change a (redraw {i} p i) * b (redraw {i} p) = b p.1 * a (p.2 i)
  rw [h,mul_comm]
  simp [redraw]

private theorem mul_unit_conj {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
  norm_num

private theorem three_means {a b c : ℂ} (ha : a = b * c) (hb : b = a * conj c)
    (hc : c = a * conj b) (hne : a ≠ 0) : ‖a‖ = 1 := by
  have hb' : b ≠ 0 := (mul_ne_zero_iff.mp (ha ▸ hne : b * c ≠ 0)).1
  have eq : a * conj a = 1 := by
    apply mul_right_cancel₀ hb'
    rw [mul_assoc,one_mul]
    calc
      _ = a * conj c := by rw [hc,map_mul,starRingEnd_self_apply]
      _ = b := hb.symm
  have hh := congrArg norm eq
  rw [norm_mul,RCLike.norm_conj,norm_one] at hh
  nlinarith [norm_nonneg a]

variable [IsProbabilityMeasure ν]

/-- Two exact factorizations for a fixed split have orthogonal isolated
generators or differ there by one constant phase. -/
theorem split_phase [Nontrivial ι] (hz : Measurable z)
    (hr : MeasurePreserving r ν (Measure.pi μ)) (hind : ProperMarginals ν z r)
    {i : ι} {u v : Z → ℂ} (mu : Measurable u) (mv : Measurable v)
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, ‖v x‖ = 1)
    (su : SingletonSplit ν r (u ∘ z) i) (sv : SingletonSplit ν r (v ∘ z) i)
    (hn : (∫ ω, conj (u (z ω)) * v (z ω) ∂ν) ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ ω ∂ν, v (z ω) = c * u (z ω) := by
  obtain ⟨a,b,ma,ua,mb,ub,ib,eu⟩ := su
  obtain ⟨d,e,md,ud,me,ue,ie,ev⟩ := sv
  let P := fun x => conj (u x) * v x
  let A := fun x => conj (a x) * d x
  let B := fun x => conj (b x) * e x
  have mP : Measurable P := (Complex.conjCLE.continuous.measurable.comp mu).mul mv
  have mA : Measurable A := (Complex.conjCLE.continuous.measurable.comp ma).mul md
  have mB : Measurable B := (Complex.conjCLE.continuous.measurable.comp mb).mul me
  have iB (x y) (h : ∀ j, j ≠ i → x j = y j) : B x = B y := by
    unfold B
    rw [ib x y h,ie x y h]
  have uP (x) : ‖P x‖ = 1 := by simp [P,norm_mul,hu,hv]
  have uA (x) : ‖A x‖ = 1 := by simp [A,norm_mul,ua,ud]
  have uB (x) : ‖B x‖ = 1 := by simp [B,norm_mul,ub,ue]
  have idP : ∀ᵐ ω ∂ν, P (z ω) = A (r ω i) * B (r ω) := by
    filter_upwards [eu,ev] with ω h k
    simp only [Function.comp_apply] at h k
    unfold P A B
    rw [h,k,map_mul]
    ac_rfl
  let p := ∫ ω, P (z ω) ∂ν
  let q := ∫ ω, A (r ω i) ∂ν
  let t := ∫ ω, B (r ω) ∂ν
  have ep : p = q * t := (integral_congr_ae idP).trans (product_split hr i mA mB iB)
  have eq : q = p * conj t := by
    have idq : ∀ᵐ ω ∂ν, A (r ω i) = P (z ω) * conj (B (r ω)) := by
      filter_upwards [idP] with ω h
      rw [h,mul_assoc,mul_unit_conj (uB _),mul_one]
    unfold q p t
    rw [integral_congr_ae idq,← integral_conj]
    exact hind i P (fun x => conj (B x)) mP (Complex.conjCLE.continuous.measurable.comp mB)
      (fun x y h => congrArg _ (iB x y h))
  have et : t = p * conj q := by
    have idt : ∀ᵐ ω ∂ν, B (r ω) = P (z ω) * conj (A (r ω i)) := by
      filter_upwards [idP] with ω h
      rw [h,mul_comm (A _),mul_assoc,mul_unit_conj (uA _),mul_one]
    unfold t p q
    rw [integral_congr_ae idt,← integral_conj]
    obtain ⟨j,hj⟩ := exists_ne i
    exact hind j P (fun x => conj (A (x i))) mP (Complex.conjCLE.continuous.measurable.comp (mA.comp (measurable_pi_apply i)))
      (fun x y h => by simp only [h i hj.symm])
  have hp := three_means ep eq et hn
  have hinter : Integrable (fun ω => P (z ω)) ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) (mP.comp hz).aestronglyMeasurable
      (Eventually.of_forall fun ω => (uP (z ω)).le)
  refine ⟨p,hp,?_⟩
  filter_upwards [saturated_mean hinter (fun ω => uP (z ω)) hp] with ω hw
  change P (z ω) = p at hw
  rw [← hw,mul_comm (P _)]
  unfold P
  rw [← mul_assoc,mul_unit_conj (hu _),one_mul]

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExact
section
/-!
# From the three-by-three square to full exact lines

The two axes can have different lengths and different coordinate
spaces. For each singleton split of each axis use all simultaneous
grouped lines that lie in the common active space. The generators can
have different phases in every split. The spanning assumption concerns
only the grouped squares. From it we derive the corresponding inclusion
for exact tuples in the original ungrouped row and column.
-/
open MeasureTheory Filter
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι κ Ω Z U : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {X : ι → Type} {Y : κ → Type} [∀ i, MeasurableSpace (X i)] [∀ j, MeasurableSpace (Y j)]
  {ν : Measure Ω} {r : Ω → (∀ i, X i)} {s : Ω → (∀ j, Y j)} {z : Ω → Z}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

private theorem nonzero_overlap {B : Set U} {v : U} (hv : v ∈ lineSpan B) (h : v ≠ 0) :
    ∃ w ∈ B, ⟪w,v⟫ ≠ 0 := by
  by_contra! hn
  have ho : v ∈ (Submodule.span ℂ B)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact hn w hw
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul _ _ _ he => rw [inner_smul_left,he,mul_zero]
  exact h ((inner_self_eq_zero (𝕜 := ℂ)).mp ((Submodule.mem_orthogonal _ _).mp hv v ho))

private theorem phase_split {i : ι} {u v : Ω → ℂ}
    (h : SingletonSplit ν r u i)
    {c : ℂ} (hc : ‖c‖ = 1) (e : ∀ᵐ ω ∂ν, v ω = c * u ω) : SingletonSplit ν r v i := by
  obtain ⟨a,b,ma,ua,mb,ub,ib,eq⟩ := h
  refine ⟨fun x => c * a x,b,measurable_const.mul ma,fun x => ?_,mb,ub,ib,?_⟩
  · rw [norm_mul,hc,ua,mul_one]
  · filter_upwards [e,eq] with ω eω hω
    rw [eω,hω,mul_assoc]

/-- The generator represented by v is exact for this three-cell split. -/
def splitLines (ν : Measure Ω) (z : Ω → Z) (r : Ω → (∀ i, X i))
    (f : U → Z → ℂ) (i : ι) : Set U :=
  {v | Measurable (f v) ∧ (∀ x, ‖f v x‖ = 1) ∧ SingletonSplit ν r (f v ∘ z) i}

variable [Fintype ι] [Fintype κ]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {ρ : ∀ j, Measure (Y j)} [∀ j, IsProbabilityMeasure (ρ j)]

def exactLines (ν : Measure Ω) (z : Ω → Z) (r : Ω → (∀ i, X i))
    (f : U → Z → ℂ) : Set U :=
  {v | Measurable (f v) ∧ (∀ x, ‖f v x‖ = 1) ∧ FullTuple ν r (f v ∘ z)}

variable [IsProbabilityMeasure ν] [Nontrivial ι] [Nontrivial κ]
  {f : U → Z → ℂ} {D : Set U}

/-- Vary the first singleton split, retaining a fixed second split.
A nonzero overlap with a generator for the new grouping forces the
same phase class by the product laws on the fixed axis. -/
theorem row_from_grouped (hz : Measurable z)
    (hr : MeasurePreserving r ν (Measure.pi μ))
    (hs : MeasurePreserving s ν (Measure.pi ρ)) (hind : ProperMarginals ν z s)
    (pair : ∀ u ∈ D, ∀ v ∈ D, ⟪u,v⟫ = ∫ ω, conj (f u (z ω)) * f v (z ω) ∂ν)
    {j : κ}
    (grouped : ∀ i, ∀ v ∈ D, v ∈ lineSpan
      (D ∩ splitLines ν z r f i ∩ splitLines ν z s f j))
    {v : U} (hd : v ∈ D) (hv : v ∈ splitLines ν z s f j) :
    v ∈ exactLines ν z r f := by
  have hn : v ≠ 0 := by
    have h : ⟪v,v⟫ = 1 := by
      rw [pair v hd v hd]
      have e (ω) : conj (f v (z ω)) * f v (z ω) = 1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv.2.1]
        norm_num
      simp [e]
    intro e
    simp [e] at h
  refine ⟨hv.1,hv.2.1,ungroup_exact μ hr (Eventually.of_forall fun ω => hv.2.1 (z ω)) ?_⟩
  intro i
  obtain ⟨w,⟨⟨wd,wr⟩,ws⟩,hnw⟩ := nonzero_overlap (grouped i v hd) hn
  rw [pair w wd v hd] at hnw
  obtain ⟨c,hc,eq⟩ := split_phase hz hs hind ws.1 hv.1 ws.2.1 hv.2.1 ws.2.2 hv.2.2 hnw
  exact phase_split wr.2.2 hc eq

/-- The required common-range inclusion for the original row and
column. D can be the range of the product of their active projections.
The only span inputs concern individual three-by-three groupings. -/
theorem ungroup_common (hz : Measurable z)
    (hr : MeasurePreserving r ν (Measure.pi μ))
    (hs : MeasurePreserving s ν (Measure.pi ρ))
    (ir : ProperMarginals ν z r) (is' : ProperMarginals ν z s)
    (pair : ∀ u ∈ D, ∀ v ∈ D, ⟪u,v⟫ = ∫ ω, conj (f u (z ω)) * f v (z ω) ∂ν)
    (grouped : ∀ i j, ∀ v ∈ D, v ∈ lineSpan
      (D ∩ splitLines ν z r f i ∩ splitLines ν z s f j)) :
    ∀ v ∈ D, v ∈ lineSpan (exactLines ν z r f ∩ exactLines ν z s f) := by
  let i := Classical.arbitrary ι
  let j := Classical.arbitrary κ
  have swapped (k : κ) (v : U) (hv : v ∈ D) :
      v ∈ lineSpan (D ∩ splitLines ν z s f k ∩ splitLines ν z r f i) := by
    rw [Set.inter_assoc,Set.inter_comm (splitLines ν z s f k),← Set.inter_assoc]
    exact grouped i k v hv
  have incl : D ∩ splitLines ν z r f i ∩ splitLines ν z s f j ⊆
      exactLines ν z r f ∩ exactLines ν z s f := by
    rintro v ⟨⟨hd,vr⟩,vs⟩
    exact ⟨row_from_grouped hz hr hs is' pair (fun k => grouped k j) hd vs,
      row_from_grouped hz hs hr ir pair swapped hd vr⟩
  exact fun v hv => Submodule.orthogonal_orthogonal_monotone
    (Submodule.span_mono incl) (grouped i j v hv)

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactLists
section
/-!
# Full local lists from the grouped square conclusion

This file connects ungroup_common to the Hilbert-space argument in
PlaneLocal. The witnesses for neighbouring pairs of parameters need
not be chosen jointly measurably.
-/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- A pointwise realization of the singleton groupings for one common
active space D. S and T may contain all phases of their exact lines.
The two inclusions link exact functions on the common probability space
to the lists on the two original axes. -/
def GroupedCommon (D S T : Set U) : Prop :=
  ∃ (ι κ Ω Z : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : Nontrivial ι)
    (_ : Nontrivial κ) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Z)
    (X : ι → Type) (Y : κ → Type) (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ j, MeasurableSpace (Y j))
    (μ : ∀ i, Measure (X i)) (ρ : ∀ j, Measure (Y j)) (ν : Measure Ω)
    (_ : ∀ i, IsProbabilityMeasure (μ i)) (_ : ∀ j, IsProbabilityMeasure (ρ j))
    (_ : IsProbabilityMeasure ν) (z : Ω → Z) (r : Ω → (∀ i, X i))
    (s : Ω → (∀ j, Y j)) (f : U → Z → ℂ),
    Measurable z ∧ MeasurePreserving r ν (Measure.pi μ) ∧
    MeasurePreserving s ν (Measure.pi ρ) ∧ ProperMarginals ν z r ∧ ProperMarginals ν z s ∧
    (∀ u ∈ D, ∀ v ∈ D, ⟪u,v⟫ = ∫ ω, conj (f u (z ω)) * f v (z ω) ∂ν) ∧
    (∀ i j, ∀ v ∈ D, v ∈ lineSpan
      (D ∩ splitLines ν z r f i ∩ splitLines ν z s f j)) ∧
    exactLines ν z r f ⊆ S ∧ exactLines ν z s f ⊆ T

theorem GroupedCommon.span {D S T : Set U} (h : GroupedCommon D S T) :
    ∀ v ∈ D, v ∈ lineSpan (S ∩ T) := by
  obtain ⟨ι,κ,Ω,Z,fi,fk,ni,nk,mΩ,mZ,X,Y,mX,mY,μ,ρ,ν,pμ,pρ,pν,z,r,s,f,
    hz,hr,hs,ir,is',pair,grouped,hrS,hsT⟩ := h
  exact fun v hv => Submodule.orthogonal_orthogonal_monotone
    (Submodule.span_mono (Set.inter_subset_inter hrS hsT))
    (ungroup_common hz hr hs ir is' pair grouped v hv)

/-- Derive the full local lists directly from the grouped square spans.
The hypotheses contain no ungrouped common-span assertion. -/
theorem grouped_full_lists [CompleteSpace U] [SecondCountableTopology U]
    {A : Type} [MeasurableSpace A] {ξ : Measure A} (P : A → U →L[ℂ] U) (S : A → Set U)
    (hp : ∀ᵐ i ∂ξ, (P i)† = P i ∧ P i ∘L P i = P i)
    (ha : ∀ᵐ i ∂ξ, ∀ u ∈ S i, P i u = u)
    (hg : ∀ᵐ i ∂ξ, ∀ᵐ j ∂ξ, GroupedCommon
      (Set.range fun v => P i (P j v)) (S i) (S j)) :
    ∀ᵐ i ∂ξ, ∀ u, P i u = u ↔ u ∈ lineSpan (S i) := by
  apply full_lists P S hp ha
  filter_upwards [hg] with i hi
  filter_upwards [hi] with j hj
  exact fun v => hj.span _ ⟨v,rfl⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactGrouped
section
/-!
# The grouped span from stationary commuting coordinates

The hypotheses of this module are stated before diagonalization. The
two source spaces are generated by operator matrix coefficients. Their
conditional contraction generates the target. The commuting unitaries
are indexed by an arbitrary measurable parameter space and share a
stationary probability law. We derive an inclusion in the span of the
simultaneous exact lines for the two grouped triples.
-/

open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {Ω H X Y Z S T R I : Type} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace I]
  {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Ordinary properties of representatives of a full L² space, taking
unimodular representatives everywhere for unimodular classes. -/
structure CellModel (ν : Measure Ω) (x : Ω → S) (p : X → S → ℂ) : Prop where
  measurable : ∀ v, Measurable (p v)
  realizes : Realizes ν (fun v => p v ∘ x)
  pair : ∀ v w, ⟪v,w⟫ = ∫ ω, conj (p v (x ω)) * p w (x ω) ∂ν
  unit : ∀ h : S → ℂ, Measurable h → (∀ t, ‖h t‖ = 1) →
    ∃ v, (∀ t, ‖p v t‖ = 1) ∧ ∀ᵐ ω ∂ν, p v (x ω) = h (x ω)

/-- Record two factorizations A = H B, C = H E of the commuting
family, on the original probability space. -/
structure PhaseSquare (ν : Measure Ω) (U : I → H →L[ℂ] H)
    (x : Ω → S) (y : Ω → T) (z : Ω → R)
    (A : S → I) (B : T → I) (D : R → I) : Prop where
  mA : Measurable A
  mB : Measurable B
  mD : Measurable D
  prod : ∀ᵐ ω ∂ν, ∀ v, U (A (x ω)) v = U (D (z ω)) (U (B (y ω)) v)

def diagonalValue (U : I → H →L[ℂ] H) (v : H) (i : I) : ℂ := ⟪v,U i v⟫

omit [MeasurableSpace I] in
theorem diagonalValue_eq {U : I → H →L[ℂ] H} {v : H} (hv : ‖v‖ = 1)
    (eig : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U i v = c • v) (i : I) :
    ‖diagonalValue U v i‖ = 1 ∧ U i v = diagonalValue U v i • v := by
  obtain ⟨c,hc,e⟩ := eig i
  have eq : diagonalValue U v i = c := by
    rw [diagonalValue,e,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    simp
  rw [eq]
  exact ⟨hc,e⟩

variable {U : I → H →L[ℂ] H} {x : Ω → S} {y : Ω → T} {z : Ω → R}
  {A : S → I} {B : T → I} {D : R → I}

theorem PhaseSquare.identity (sq : PhaseSquare ν U x y z A B D)
    {v : H} (hv : ‖v‖ = 1) (eig : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ U i v = c • v) :
    ∀ᵐ ω ∂ν, diagonalValue U v (A (x ω)) =
      diagonalValue U v (D (z ω)) * diagonalValue U v (B (y ω)) := by
  have dv := diagonalValue_eq hv eig
  filter_upwards [sq.prod] with ω hω
  have e := hω v
  rw [(dv _).2,(dv (B (y ω))).2,map_smul,(dv _).2,smul_smul,mul_comm] at e
  exact (smul_left_injective ℂ (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))) e

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [SecondCountableTopology H] in
theorem diagonalValue_measurable (mu : ∀ v, Measurable fun i => U i v) (v : H) :
    Measurable (diagonalValue U v) :=
  (innerSL ℂ v).continuous.measurable.comp (mu v)

variable {α β : Type} {L : α → Type} {N : β → Type}
  [∀ i, MeasurableSpace (L i)] [∀ j, MeasurableSpace (N j)]
  {r : Ω → (∀ i, L i)} {s : Ω → (∀ j, N j)} {i : α} {j : β}
  {p : Z → R → ℂ}

omit [SecondCountableTopology H] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] in
theorem PhaseSquare.line {a : L i → I} {t : (∀ k, L k) → T}
    (sq : PhaseSquare ν U (fun ω => r ω i) (t ∘ r) z a B D)
    (mt : Measurable t) (it : ∀ l l', (∀ k, k ≠ i → l k = l' k) → t l = t l')
    (mu : ∀ v, Measurable fun k => U k v) {v : H} (hv : ‖v‖ = 1)
    (eig : ∀ k, ∃ c : ℂ, ‖c‖ = 1 ∧ U k v = c • v)
    {w : Z} (mw : Measurable (p w)) (uw : ∀ z, ‖p w z‖ = 1)
    (ew : ∀ᵐ ω ∂ν, p w (z ω) = diagonalValue U v (D (z ω))) :
    w ∈ splitLines ν z r p i := by
  have dv := diagonalValue_eq hv eig
  have md := diagonalValue_measurable mu v
  refine ⟨mw,uw,fun x => diagonalValue U v (a x),
    fun l => conj (diagonalValue U v (B (t l))),
    md.comp sq.mA,fun x => (dv _).1,
    Complex.conjCLE.continuous.measurable.comp (md.comp (sq.mB.comp mt)),?_,?_,?_⟩
  · intro l
    rw [RCLike.norm_conj,(dv _).1]
  · intro l l' h
    simp only [it l l' h]
  · filter_upwards [ew,sq.identity hv eig] with ω hω he
    simp only [Function.comp_apply] at he ⊢
    rw [hω,he,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,(dv _).1]
    simp

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] [CompleteSpace H]
  [IsProbabilityMeasure ν] {t : (∀ k, L k) → T} {a : L i → I}
  {c : N j → I} {e : (∀ k, N k) → I}
  {f : X → L i → ℂ} {g : Y → T → ℂ}

set_option maxHeartbeats 600000 in
/-- Output in exactly the form used by ungroup_common for one pair
of singleton splits. No common eigenvectors, diagonal entries, exact
line lists or exact spanning assertions are assumed. -/
theorem grouped_from_stationary
    (mu : ∀ v, Measurable fun k => U k v)
    (isom : ∀ k x y, ⟪U k x,U k y⟫ = ⟪x,y⟫)
    (comm : ∀ k l x, U k (U l x) = U l (U k x))
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} [IsProbabilityMeasure ξ]
    (V : Ξ → H ≃ₗᵢ[ℂ] H) (mv : ∀ w, Measurable fun u => V u w)
    (inv : ∀ k w, ξ.map (fun u => U k (V u w)) = ξ.map (fun u => V u w))
    (hz : Measurable z) (hr : Measurable r) (mt : Measurable t)
    (it : ∀ l l', (∀ k, k ≠ i → l k = l' k) → t l = t l')
    (ie : ∀ l l', (∀ k, k ≠ j → l k = l' k) → e l = e l')
    (row : PhaseSquare ν U (fun ω => r ω i) (t ∘ r) z a B D)
    (col : PhaseSquare ν U (fun ω => s ω j) (id ∘ s) z c e D)
    (ind : ν.map (fun ω => (z ω,t (r ω))) = (ν.map z).prod (ν.map (t ∘ r)))
    (xf : CellModel ν (fun ω => r ω i) f)
    (yg : CellModel ν (t ∘ r) g) (zp : CellModel ν z p)
    (M : X →L[ℂ] Y →L[ℂ] Z) (P : X →L[ℂ] X) (Q : Y →L[ℂ] Y) (R₀ : Z →L[ℂ] Z)
    (test : ∀ x y w, ⟪w,M x y⟫ =
      ∫ ω, conj (p w (z ω)) * (f x (r ω i) * g y (t (r ω))) ∂ν)
    (idem : R₀ ∘L R₀ = R₀)
    (left : ∀ x y, R₀ (M x y) = M (P x) y)
    (right : ∀ x y, R₀ (M x y) = M x (Q y))
    (xp : ∀ u, P u ∈ lineSpan (slices ν (fun x ω => f x (r ω i))
      (fun ω => U (a (r ω i)))))
    (yp : ∀ u, Q u ∈ lineSpan (slices ν (fun y ω => g y (t (r ω)))
      (fun ω => U (B (t (r ω))))))
    (ran : ∀ w, R₀ w ∈ lineSpan (Set.range fun q : X × Y => M q.1 q.2))
    (active : ∀ w, w ∈ splitLines ν z r p i → w ∈ splitLines ν z s p j →
      w ∈ Set.range R₀) :
    ∀ v ∈ Set.range R₀, v ∈ lineSpan
      (Set.range R₀ ∩ splitLines ν z r p i ∩ splitLines ν z s p j) := by
  obtain ⟨J,b,hb⟩ := diagonalize_stationary U isom comm V mv inv
  have norm (n : J) := b.orthonormal.1 n
  have eig (n : J) (k) := hb k n
  have dv (n : J) := diagonalValue_eq (norm n) (eig n)
  have md (n : J) := diagonalValue_measurable mu (b n)
  choose χ _χ hχ using fun n => xf.unit _ ((md n).comp row.mA) (fun u => (dv n (a u)).1)
  choose ψ _ψ hψ using fun n => yg.unit _ ((md n).comp row.mB) (fun u => (dv n (B u)).1)
  choose θ uθ hθ using fun n => zp.unit _ ((md n).comp row.mD) (fun u => (dv n (D u)).1)
  have dx (n : J) : ∀ᵐ ω ∂ν, U (a (r ω i)) (b n) = f (χ n) (r ω i) • b n := by
    filter_upwards [hχ n] with ω hw
    rw [hw]
    exact (dv n _).2
  have dy (n : J) : ∀ᵐ ω ∂ν, U (B (t (r ω))) (b n) = g (ψ n) (t (r ω)) • b n := by
    filter_upwards [hψ n] with ω hw
    simp only [Function.comp_apply] at hw
    rw [hw]
    exact (dv n _).2
  have gen (n m : J) : ∃ d : ℂ, M (χ n) (ψ m) = d • θ n := by
    have split : ∀ᵐ ω ∂ν, f (χ n) (r ω i) = p (θ n) (z ω) * g (ψ n) (t (r ω)) := by
      filter_upwards [hχ n,hψ n,hθ n,row.identity (norm n) (eig n)] with ω h₁ h₂ h₃ he
      simp only [Function.comp_apply] at h₁ h₂ h₃ he
      rw [h₁,h₂,h₃,he]
    exact ⟨_,diagonal_contract hz (mt.comp hr) ind (zp.measurable (θ n))
      (yg.measurable (ψ n)) (yg.measurable (ψ m)) split zp.measurable
      (fun w => zp.pair w (θ n)) (test (χ n) (ψ m))⟩
  have span := grouped_contraction_span b xf.realizes yg.realizes
    (χ := χ) (ψ := ψ) dx dy M P Q R₀ idem left right xp yp gen ran
  have sub : Set.range θ ⊆ Set.range R₀ ∩ splitLines ν z r p i ∩ splitLines ν z s p j := by
    rintro _ ⟨n,rfl⟩
    have hrow := row.line mt it mu (norm n) (eig n) (zp.measurable (θ n)) (uθ n) (hθ n)
    have hcol : θ n ∈ splitLines ν z s p j := by
      have col' : PhaseSquare ν U (fun ω => s ω j) (e ∘ s) z c id D :=
        ⟨col.mA,measurable_id,col.mD,col.prod⟩
      exact col'.line col.mB ie mu (norm n) (eig n) (zp.measurable (θ n)) (uθ n) (hθ n)
    exact ⟨⟨active _ hrow hcol,hrow⟩,hcol⟩
  rintro _ ⟨w,rfl⟩
  exact Submodule.orthogonal_orthogonal_monotone (Submodule.span_mono sub) (span w)

end Dynamics.JointRotation.Plane
end
end
