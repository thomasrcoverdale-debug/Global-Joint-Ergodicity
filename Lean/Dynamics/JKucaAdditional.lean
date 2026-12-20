import Dynamics.AdvanceBridge
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Dynamics.JRotationKuca
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Source module Dynamics.JKucaDiffuse
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

/-- The scalar coefficients stay bounded and concentrate on no rational
    number, in the sense of relative block lengths in the full sample. -/
structure Diffuse (b : ∀ N, Layout N) (a : ℕ → ℕ → ℝ) : Prop where
  bounded : ∃ R : ℝ, ∀ᶠ N in atTop, ∀ i ∈ (b N).labels, |a N i| ≤ R
  small : ∀ r : ℚ, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ᶠ N in atTop,
      (((b N).labels.filter fun i => |a N i - r| < η).card : ℝ) * (b N).width / N ≤ δ

variable {b : ∀ N, Layout N} {a : ℕ → ℕ → ℝ}

/-- Diagonal selection of an irrational limiting coefficient in any
    family of blocks of positive upper sample proportion. -/
theorem Diffuse.select (ha : Diffuse b a)
    (G : ℕ → Finset ℕ) (hG : ∀ N, G N ⊆ (b N).labels)
    (δ : ℝ) (hd : 0 < δ)
    (hf : ∃ᶠ N in atTop, δ ≤ ((G N).card:ℝ) * (b N).width / N) :
    ∃ (M i : ℕ → ℕ) (x : ℝ), Tendsto M atTop atTop ∧
      (∀ m, i m ∈ G (M m)) ∧ Irrational x ∧
      Tendsto (fun m => a (M m) (i m)) atTop (𝓝 x) := by
  obtain ⟨r,hr⟩ := exists_surjective_nat ℚ
  let u (k : ℕ) := δ / (2:ℝ)^k
  have hu (k : ℕ) : 0 < u k := by unfold u; positivity
  choose η hη hbad using fun k => ha.small (r k) (u (k+1)) (hu _)
  let B (k N : ℕ) := (b N).labels.filter fun i => |a N i - r k| < η k
  let A (k N : ℕ) := (G N).filter fun i => ∀ j < k, η j ≤ |a N i - r j|
  have hA (k : ℕ) : ∃ᶠ N in atTop, u k ≤ ((A k N).card:ℝ) * (b N).width / N := by
    induction k with
    | zero => simpa [u,A] using hf
    | succ k ih =>
      refine (ih.and_eventually (hbad k)).mono ?_
      intro N hN
      obtain ⟨h₀,h₁⟩ := hN
      change ((B k N).card:ℝ) * (b N).width / N ≤ u (k+1) at h₁
      have hs : A k N ⊆ A (k+1) N ∪ B k N := by
        intro i hi
        obtain ⟨hi,hj⟩ := mem_filter.mp hi
        by_cases he : |a N i - r k| < η k
        · exact mem_union_right _ (mem_filter.mpr ⟨hG N hi,he⟩)
        refine mem_union_left _ (mem_filter.mpr ⟨hi,fun j hj' => ?_⟩)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h|rfl
        · exact hj j h
        · exact le_of_not_gt he
      have hcard : ((A k N).card:ℝ) ≤ (A (k+1) N).card + ((B k N).card:ℝ) := by
        exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
      have h₂ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (b N).width)) (Nat.cast_nonneg N)
      rw [add_mul,add_div] at h₂
      have h₃ : u k = u (k+1) + u (k+1) := by
        unfold u
        rw [pow_succ]
        field_simp
        ring
      linarith
  obtain ⟨R,hR⟩ := ha.bounded
  have hsel (k : ℕ) : ∃ N ≥ k, ∃ i ∈ A k N, |a N i| ≤ R := by
    obtain ⟨N,hN,hm,hr'⟩ := frequently_atTop.mp ((hA k).and_eventually hR) k
    have hn : (A k N).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at hm
      have hneg : u k ≤ 0 := by simpa using hm
      exact not_le_of_gt (hu k) hneg
    obtain ⟨i,hi⟩ := hn
    exact ⟨N,hN,i,hi,hr' _ (hG N (mem_filter.mp hi).1)⟩
  choose M hM i hi hb using hsel
  have hm : Tendsto M atTop atTop := tendsto_atTop_mono hM tendsto_id
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_Icc (a:=-R) (b:=R)).tendsto_subseq
    (x:=fun k => a (M k) (i k)) (fun k => abs_le.mp (hb k))
  refine ⟨M ∘ φ,i ∘ φ,x,hm.comp hφ.tendsto_atTop,
    fun k => (mem_filter.mp (hi (φ k))).1,?_,hx⟩
  rintro ⟨q,rfl⟩
  obtain ⟨j,rfl⟩ := hr q
  obtain ⟨k,hk,he⟩ := ((hφ.tendsto_atTop.eventually (eventually_gt_atTop j)).and
    (Metric.tendsto_nhds.mp hx (η j) (hη _))).exists
  rw [Real.dist_eq] at he
  exact (not_lt.mpr ((mem_filter.mp (hi (φ k))).2 j hk)) he

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaProgression
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

def start (q W i : ℕ) := i % q + q * (W * (i / q))

/-- Split consecutive runs of qW sample points into q progressions each.
    Their centers are the first points. -/
def progressions (N q W : ℕ) (hq : 0 < q) (hW : 0 < W) : Layout N where
  labels := range (N / (q*W) * q)
  width := W
  loc := fun p => start q W p.1 + q * p.2
  inside := by
    rintro ⟨i,n⟩ h
    obtain ⟨hi,hn⟩ := mem_product.mp h
    have ht := (Nat.div_lt_iff_lt_mul hq).mpr (mem_range.mp hi)
    have hm := Nat.mul_le_mul_left W (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hm
    have h₁ : W * (i/q) + n < W * (N/(q*W)) :=
      (Nat.add_lt_add_left (mem_range.mp hn) _).trans_le hm
    have h₂ := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h₁)
    rw [Nat.mul_succ,← Nat.mul_assoc q W] at h₂
    replace h₂ := h₂.trans (Nat.mul_div_le N (q*W))
    change i % q + q * (W * (i / q)) + q * n < N
    rw [add_assoc, ← Nat.mul_add, add_comm]
    exact (Nat.add_lt_add_left (Nat.mod_lt i hq) _).trans_le h₂
  inj := by
    rintro ⟨i,n⟩ h ⟨j,m⟩ h' e
    have hn : n < W := mem_range.mp (mem_product.mp h).2
    have hm : m < W := mem_range.mp (mem_product.mp h').2
    change i % q + q * (W * (i/q)) + q*n = j % q + q * (W * (j/q)) + q*m at e
    rw [add_assoc,← Nat.mul_add,add_assoc,← Nat.mul_add] at e
    have h₁ := (Nat.div_mod_unique hq).mpr ⟨e,Nat.mod_lt i hq⟩
    have h₂ := (Nat.div_mod_unique hq).mpr
      ⟨(rfl : j % q + q * (W * (j/q) + m) = _),Nat.mod_lt j hq⟩
    have h₃ := h₁.1.symm.trans h₂.1
    have h₄ := h₁.2.symm.trans h₂.2
    rw [add_comm _ n, add_comm _ m] at h₃
    have h₅ := (Nat.div_mod_unique hW).mpr ⟨h₃,hn⟩
    have h₆ := (Nat.div_mod_unique hW).mpr ⟨(rfl : m + W * (j/q) = _),hm⟩
    have h₇ := h₅.1.symm.trans h₆.1
    have hi : i = j := by
      calc
        _ = i % q + q * (i / q) := (Nat.mod_add_div i q).symm
        _ = _ := by rw [h₄,h₇,Nat.mod_add_div]
    exact Prod.ext hi (h₅.2.symm.trans h₆.2)

theorem remainder (N q W : ℕ) (hq : 0 < q) (hW : 0 < W) :
    (progressions N q W hq hW).rest.card = N % (q*W) := by
  let b := progressions N q W hq hW
  have h : b.rest.card + b.points.card = N := by
    simpa [Layout.rest] using card_sdiff_add_card_eq_card b.pts
  have h₂ : b.points.card = N / (q*W) * (q*W) := by
    rw [Layout.points,card_image_of_injOn b.inj,card_product,card_range]
    change (range (N / (q*W) * q)).card * W = _
    rw [card_range, Nat.mul_assoc]
  rw [h₂] at h
  exact Nat.add_right_cancel (h.trans (Nat.mod_add_div' _ _).symm)

/-- Admissible steps and block lengths. -/
structure Steps where
  q : ℕ → ℕ
  W : ℕ → ℕ
  positive : ∀ N, 0 < q N
  nonempty : ∀ N, 0 < W N
  grows : Tendsto W atTop atTop
  short : Tendsto (fun N => ((q N * W N:ℕ):ℝ) / N) atTop (𝓝 0)

def Steps.b (s : Steps) (N : ℕ) :=
  progressions N (s.q N) (s.W N) (s.positive N) (s.nonempty N)

theorem Steps.covers (s : Steps) :
    Tendsto (fun N => ((s.b N).rest.card : ℝ) / N) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s.short
  · exact Eventually.of_forall fun _ => by positivity
  · refine Eventually.of_forall fun N => ?_
    rw [Steps.b,remainder]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mod_lt N (Nat.mul_pos (s.positive N) (s.nonempty N))).le)
      (Nat.cast_nonneg _)

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaTaylor
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

/-- Taylor data at the first sample in a real interpolation of a block. -/
def top (g : ℝ → ℝ) (W k : ℕ) : ℝ :=
  (k.factorial:ℝ)⁻¹ * iteratedDerivWithin k g (Set.Icc 0 (W:ℝ)) 0

def jet (g : ℝ → ℝ) (W d : ℕ) : ℝ[X] :=
  ∑ k ∈ range (d+1), C (top g W k) * X^k

theorem jet_degree (g : ℝ → ℝ) (W d : ℕ) : (jet g W d).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [jet,finset_sum_coeff]
  apply sum_eq_zero
  intro k hk
  rw [coeff_C_mul_X_pow,if_neg (by have h := mem_range.mp hk; omega)]

theorem jet_top (g : ℝ → ℝ) (W d : ℕ) : (jet g W d).coeff d = top g W d := by
  rw [jet,finset_sum_coeff]
  simp [coeff_C_mul_X_pow]

theorem jet_eval (g : ℝ → ℝ) (W d : ℕ) (x : ℝ) :
    (jet g W d).eval x = taylorWithinEval g d (Set.Icc 0 (W:ℝ)) 0 x := by
  rw [jet,eval_finset_sum,taylor_within_apply]
  apply sum_congr rfl
  intro k _
  rw [eval_mul,eval_C,eval_pow,eval_X,top,smul_eq_mul,sub_zero]
  ring

theorem jet_error (g : ℝ → ℝ) (W d n : ℕ) (hn : n ≤ W)
    (hg : ContDiffOn ℝ ((d:ℕ) + 1) g (Set.Icc 0 (W:ℝ))) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ x ∈ Set.Icc 0 (W:ℝ), |iteratedDerivWithin (d+1) g (Set.Icc 0 (W:ℝ)) x| ≤ B) :
    |g n - (jet g W d).eval (n:ℝ)| ≤ B * (W:ℝ) ^ (d+1) / d.factorial := by
  have hx : (n:ℝ) ∈ Set.Icc 0 (W:ℝ) := ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hn⟩
  have he := taylor_mean_remainder_bound (n:=d) (Nat.cast_nonneg W) hg hx
    (C:=B) (fun y hy => by simpa only [Real.norm_eq_abs] using h y hy)
  rw [Real.norm_eq_abs,sub_zero] at he
  rw [jet_eval]
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 (d+1)) hb) (Nat.cast_nonneg _))

/-- Inputs in real calculus and counting for scalar Fourier cancellation.
    The highest coefficient need not be constant across blocks. -/
structure Jets (f : ℕ → ℝ) where
  s : Steps
  d : ℕ
  g : ℕ → ℕ → ℝ → ℝ
  B : ℕ → ℝ
  η : ℕ → ℝ
  near : ∀ N, ∀ i ∈ (s.b N).labels, ∀ n < s.W N,
    |f (N + (start (s.q N) (s.W N) i + s.q N * n)) - g N i n| ≤ η N
  smooth : ∀ N, ∀ i ∈ (s.b N).labels, ContDiffOn ℝ ((d+1:ℕ) + 1)
    (g N i) (Set.Icc 0 (s.W N:ℝ))
  pos : ∀ N, 0 ≤ B N
  deriv : ∀ N, ∀ i ∈ (s.b N).labels, ∀ x ∈ Set.Icc 0 (s.W N:ℝ),
    |iteratedDerivWithin ((d+1)+1) (g N i) (Set.Icc 0 (s.W N:ℝ)) x| ≤ B N
  small : Tendsto (fun N => η N + B N * (s.W N:ℝ) ^ ((d+1)+1) / (d+1).factorial) atTop (𝓝 0)
  diffuse : Diffuse s.b (fun N i => top (g N i) (s.W N) (d+1))

variable {f : ℕ → ℝ}

def Jets.model (A : Jets f) : PolynomialModel f where
  b := A.s.b
  grows := A.s.grows
  covers := A.s.covers
  select := by
    intro G hG δ hd hf
    obtain ⟨M,i,x,hM,hi,hx,ht⟩ := A.diffuse.select G hG δ hd hf
    let p (m : ℕ) := jet (A.g (M m) (i m)) (A.s.W (M m)) (A.d+1)
    refine ⟨M,i,p,A.d,x,hM,hi,hx,fun _ => jet_degree _ _ _,?_,?_⟩
    · simpa only [p,jet_top] using ht
    · intro ε he
      filter_upwards [(A.small.comp hM).eventually (gt_mem_nhds he)] with m hm
      intro n hn
      have hj := hG (M m) (hi m)
      have q := jet_error (A.g (M m) (i m)) (A.s.W (M m)) (A.d+1) n
        (Nat.le_of_lt hn) (A.smooth _ _ hj) (A.B (M m)) (A.pos _) (A.deriv _ _ hj)
      have he' := (add_le_add (A.near (M m) (i m) hj n hn) q).trans_lt hm
      exact lt_of_le_of_lt (abs_sub_le _ _ _) he'

theorem Jets.cancellation (A : Jets f) :
    Tendsto (fun N => mean N (fun n => wave (f n))) atTop (𝓝 0) := A.model.cancellation

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaLaw
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open MeasureTheory

variable {b : ∀ N, Layout N} {a : ℕ → ℕ → ℝ}
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Only concentration near rationals matters. Convergence against bounded
    continuous functions suffices when the limit has no rational atoms. -/
theorem diffuse_of_law (μ : Measure X) [IsFiniteMeasure μ]
    (T : X → ℝ) (hT : Measurable T)
    (hn : ∀ r : ℚ, ∀ᵐ x ∂μ, T x ≠ r)
    (hb : ∃ R : ℝ, ∀ᶠ N in atTop, ∀ i ∈ (b N).labels, |a N i| ≤ R)
    (law : ∀ F : ℝ → ℝ, Continuous F → (∀ z, F z ∈ Set.Icc 0 1) →
      Tendsto (fun N => (∑ i ∈ (b N).labels, F (a N i)) * (b N).width / N)
        atTop (𝓝 (∫ x, F (T x) ∂μ))) : Diffuse b a := by
  refine ⟨hb,?_⟩
  intro r δ hd
  let F (k : ℕ) (z : ℝ) := max 0 (1 - k * |z-r|)
  have hF (k : ℕ) : Continuous (F k) := by unfold F; fun_prop
  have hr (k : ℕ) (z : ℝ) : F k z ∈ Set.Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩
  have ht : Tendsto (fun k => ∫ x, F k (T x) ∂μ) atTop (𝓝 0) := by
    have he := tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun k x => F k (T x)) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
      (fun k => ((hF k).measurable.comp hT).aestronglyMeasurable)
      (integrable_const _)
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hr k (T x)).1]
        exact (hr _ _).2)
    simp only [integral_zero] at he
    apply he
    filter_upwards [hn r] with x hx
    have h' : Tendsto (fun k : ℕ => (k:ℝ) * |T x - r|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr hx))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h'.eventually (eventually_ge_atTop 1)] with k hk
    exact (max_eq_left (sub_nonpos.mpr hk)).symm
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (half_pos hd)))).exists
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨1/2/(k:ℝ),by positivity,?_⟩
  filter_upwards [(law (F k) (hF k) (hr k)).eventually (gt_mem_nhds he)] with N hN
  let s := (b N).labels.filter fun i => |a N i - r| < 1/2/(k:ℝ)
  have h₁ (i : ℕ) (hi : i ∈ s) : (1:ℝ)/2 ≤ F k (a N i) := by
    have h' := (lt_div_iff₀ hk').mp (mem_filter.mp hi).2
    apply le_trans _ (le_max_right _ _)
    linarith
  have hc : (s.card:ℝ) * (1/2) ≤ ∑ i ∈ (b N).labels, F k (a N i) := by
    have hi := (sum_le_sum h₁).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => (hr k (a N i)).1))
    simpa only [sum_const,nsmul_eq_mul] using hi
  have hi := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (b N).width))
    (Nat.cast_nonneg N)).trans_lt hN
  change (s.card:ℝ) * (b N).width / N ≤ δ
  change (s.card:ℝ) * (1/2) * (b N).width / N < δ/2 at hi
  have hh : (s.card:ℝ) * (b N).width / N = 2 * ((s.card:ℝ) * (1/2) * (b N).width / N) := by ring
  rw [hh]
  exact ((mul_lt_mul_of_pos_left hi zero_lt_two).trans_eq (by ring)).le

/-- A nonzero angular profile times an injective radial scale has no
    atoms under a product law with atomless radial marginal. -/
theorem radial_no_atoms (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms ν]
    (u : X → ℝ) (v : Y → ℝ) (hu : Measurable u) (hv : Measurable v)
    (h₀ : ∀ᵐ x ∂μ, u x ≠ 0) (hi : Function.Injective v) (r : ℝ) :
    ∀ᵐ z ∂μ.prod ν, u z.1 * v z.2 ≠ r := by
  rw [Measure.ae_prod_iff_ae_ae]
  · filter_upwards [h₀] with x hx
    rw [ae_iff]
    apply Set.Subsingleton.measure_zero
    intro y hy y' hy'
    exact hi (mul_left_cancel₀ hx ((not_ne_iff.mp hy).trans (not_ne_iff.mp hy').symm))
  · exact (measurableSet_eq_fun
      ((hu.comp measurable_fst).mul (hv.comp measurable_snd)) measurable_const).compl

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaAngular
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open MeasureTheory

/-- Real traces of nonzero entire functions have countably many zeros. -/
theorem real_trace_zeros (f : ℝ → ℝ) (g : ℂ → ℂ) (hd : Differentiable ℂ g)
    (he : ∀ x : ℝ, g x = f x) (h : ∃ x : ℝ, f x ≠ 0) :
    {x | f x = 0}.Countable := by
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ => hd.analyticAt z
  have hz : {z | g z ≠ 0} ∈ Filter.codiscrete ℂ := by
    refine (hg.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left ?_
    intro hzero
    obtain ⟨x,hx⟩ := h
    have eq := hzero (Set.mem_univ (x:ℂ))
    rw [he] at eq
    exact hx (Complex.ofReal_eq_zero.mp eq)
  let D := {z | g z ≠ 0}ᶜ
  haveI : DiscreteTopology D := (mem_codiscrete'.mp hz).2
  have hc : D.Countable := Set.countable_coe_iff.mp
    (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  apply (hc.preimage Complex.ofReal_injective).mono
  intro x hx
  change ¬ g x ≠ 0
  rw [he,show f x = 0 from hx,Complex.ofReal_zero]
  exact not_not.mpr rfl

variable {ι : Type*} [Fintype ι]

def harmonics (h : ι → ℕ) (t : ι → ℝ) (x : ℝ) :=
  ∑ i, t i * Real.sin (h i * x)

theorem harmonic_ae (μ : Measure ℝ) [NoAtoms μ]
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (t : ι → ℝ) (ht : t ≠ 0) : ∀ᵐ x ∂μ, harmonics h t x ≠ 0 := by
  let g (z : ℂ) := ∑ i, (t i : ℂ) * Complex.sin (h i * z)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have he (x : ℝ) : g x = harmonics h t x := by
    simp [g,harmonics,Complex.ofReal_sin]
  have hn : ∃ x, harmonics h t x ≠ 0 := by
    by_contra! h0
    exact ht (funext fun i => sine_independent h hp hi univ t h0 i (mem_univ _))
  rw [ae_iff]
  simpa only [not_ne_iff] using (real_trace_zeros _ g hg he hn).measure_zero μ

/-- The limiting coefficient law for sine profiles has no atoms.
    Radial and angular marginals are independent and atomless. -/
theorem harmonic_no_atoms {Y : Type*} [MeasurableSpace Y]
    (μ : Measure ℝ) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ] [NoAtoms ν]
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (t : ι → ℝ) (ht : t ≠ 0)
    (v : Y → ℝ) (hv : Measurable v) (hv' : Function.Injective v) (r : ℝ) :
    ∀ᵐ z ∂μ.prod ν, harmonics h t z.1 * v z.2 ≠ r :=
  radial_no_atoms μ ν (harmonics h t) v (by unfold harmonics; fun_prop) hv
    (harmonic_ae μ h hp hi t ht) hv' r

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaCenters
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open MeasureTheory
variable {b : ∀ N, Layout N} {a c : ℕ → ℕ → ℝ}

theorem Diffuse.perturb (h : Diffuse b a)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ i ∈ (b N).labels, |c N i - a N i| < ε) :
    Diffuse b c := by
  constructor
  · obtain ⟨R,hR⟩ := h.bounded
    refine ⟨R+1,?_⟩
    filter_upwards [hp 1 zero_lt_one,hR] with N h₁ h₂
    intro i hi
    linarith [abs_sub_abs_le_abs_sub (c N i) (a N i), h₁ i hi, h₂ i hi]
  intro r δ hd
  obtain ⟨η,hη,hB⟩ := h.small r δ hd
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [hp _ (half_pos hη),hB] with N h₁ h₂
  refine le_trans ?_ h₂
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i h'
  obtain ⟨hi,hc⟩ := mem_filter.mp h'
  have ht := h₁ i hi
  rw [abs_sub_comm] at ht
  exact mem_filter.mpr ⟨hi, lt_of_le_of_lt (abs_sub_le _ (c N i) _) (by linarith)⟩

abbrev Radii := Set.Icc (1:ℝ) 2
abbrev Position := ℝ × Radii

/-- Convergence of the block centers against continuous tests. -/
def CenterLaw (b : ∀ N, Layout N) (z : ℕ → ℕ → Position)
    (μ : Measure ℝ) (ν : Measure Radii) : Prop :=
  ∀ F : Position → ℝ, Continuous F → (∀ x, F x ∈ Set.Icc 0 1) →
    Tendsto (fun N => (∑ i ∈ (b N).labels, F (z N i)) * (b N).width / N)
      atTop (𝓝 (∫ x, F x ∂μ.prod ν))

variable {ι : Type*} [Fintype ι]

def leading (h : ι → ℕ) (t : ι → ℝ) (K : ℕ) (z : Position) :=
  harmonics h t z.1 * (z.2:ℝ)^K

theorem harmonic_diffuse {μ : Measure ℝ} {ν : Measure Radii}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ] [NoAtoms ν]
    {z : ℕ → ℕ → Position} (law : CenterLaw b z μ ν)
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (t : ι → ℝ) (ht : t ≠ 0) (K : ℕ) (hk : 0 < K) :
    Diffuse b (fun N i => leading h t K (z N i)) := by
  have hcont : Continuous (leading h t K) := by unfold leading harmonics; fun_prop
  have v : Function.Injective (fun y : Radii => (y:ℝ)^K) := by
    intro x y e
    exact Subtype.ext ((pow_left_strictMonoOn₀ hk.ne').injOn
      (show (0:ℝ) ≤ x.val from zero_le_one.trans x.property.1)
      (show (0:ℝ) ≤ y.val from zero_le_one.trans y.property.1) e)
  refine diffuse_of_law (μ.prod ν) (leading h t K) hcont.measurable
    (fun r => harmonic_no_atoms μ ν h hp hi t ht _ (by fun_prop) v r) ?_ ?_
  · refine ⟨(∑ i, |t i|) * 2^K,Eventually.of_forall (fun N i _ => ?_)⟩
    unfold leading harmonics
    rw [abs_mul,abs_pow,abs_of_nonneg (zero_le_one.trans (z N i).2.property.1)]
    apply mul_le_mul _ (pow_le_pow_left₀ (zero_le_one.trans (z N i).2.property.1)
      (z N i).2.property.2 K) (pow_nonneg (zero_le_one.trans (z N i).2.property.1) K) (by positivity)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · exact fun F hF hF' => law (F ∘ leading h t K) (hF.comp hcont) (fun x => hF' _)

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaDeriv
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open JointRotation MeasureTheory

/-- Remaining estimates on the sine progressions. The inputs concern
    the choice of steps, distribution of centers, and real derivatives.
    No cancellation or nonconcentration conclusion is assumed. -/
structure HarmonicData (f : ℕ → ℝ) where
  s : Steps
  d : ℕ
  g : ℕ → ℕ → ℝ → ℝ
  B : ℕ → ℝ
  η : ℕ → ℝ
  near : ∀ N, ∀ i ∈ (s.b N).labels, ∀ n < s.W N,
    |f (N + (start (s.q N) (s.W N) i + s.q N * n)) - g N i n| ≤ η N
  smooth : ∀ N, ∀ i ∈ (s.b N).labels, ContDiffOn ℝ ((d+1:ℕ) + 1)
    (g N i) (Set.Icc 0 (s.W N:ℝ))
  pos : ∀ N, 0 ≤ B N
  deriv : ∀ N, ∀ i ∈ (s.b N).labels, ∀ x ∈ Set.Icc 0 (s.W N:ℝ),
    |iteratedDerivWithin ((d+1)+1) (g N i) (Set.Icc 0 (s.W N:ℝ)) x| ≤ B N
  small : Tendsto (fun N => η N + B N * (s.W N:ℝ) ^ ((d+1)+1) / (d+1).factorial) atTop (𝓝 0)
  z : ℕ → ℕ → Position
  μ : Measure ℝ
  ν : Measure Radii
  mf : IsFiniteMeasure μ
  nf : IsFiniteMeasure ν
  ma : NoAtoms μ
  na : NoAtoms ν
  law : CenterLaw s.b z μ ν
  r : ℕ
  h : Fin r → ℕ
  hp : ∀ i, 0 < h i
  hi : Function.Injective h
  t : Fin r → ℝ
  ht : t ≠ 0
  K : ℕ
  hk : 0 < K
  leading_term : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ i ∈ (s.b N).labels,
    |top (g N i) (s.W N) (d+1) - leading h t K (z N i)| < ε

def HarmonicData.model {f : ℕ → ℝ} (A : HarmonicData f) : PolynomialModel f := by
  letI := A.mf
  letI := A.nf
  letI := A.ma
  letI := A.na
  have hc := harmonic_diffuse A.law A.h A.hp A.hi A.t A.ht A.K A.hk
  exact (Jets.mk A.s A.d A.g A.B A.η A.near A.smooth A.pos A.deriv A.small
    (hc.perturb A.leading_term)).model

theorem HarmonicData.cancellation {f : ℕ → ℝ} (A : HarmonicData f) :
    Tendsto (fun N => mean N (fun n => wave (f n))) atTop (𝓝 0) := A.model.cancellation

variable {ι : Type} [Fintype ι]

/-- Family II up to the step, center and derivative estimates for each
    surviving scalar polynomial. -/
theorem sineII_deriv (p : ι → ℚ[X])
    (hp : LinearIndependent ℚ (fun i : Option ι => i.elim 1 p))
    (K : ℕ) (hK : ∀ i, (p i).natDegree ≤ K)
    (est : ∀ q : ℝ[X], 0 < q.natDegree →
      Nonempty (HarmonicData (fun n => q.eval (n:ℝ) * Real.sin n))) :
    Cancels (empirical (times (fun i n =>
      ((p i).map (algebraMap ℚ ℝ)).eval (n:ℝ) * Real.sin n))) :=
  sineII_cancels p hp K hK (fun q hq => (est q hq).map HarmonicData.model)

/-- Family III up to the analogous estimates for sums of harmonics.
    Real nonzero multipliers may cancel some of the terms. -/
theorem sineIII_deriv (K : ℕ) (hK : 1 ≤ K)
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (est : ∀ t : ι → ℝ, t ≠ 0 →
      Nonempty (HarmonicData (fun n => (n:ℝ)^K * ∑ i, t i * Real.sin ((h i:ℝ) * n)))) :
    Cancels (empirical (times (fun i n => (n:ℝ)^K * Real.sin ((h i:ℝ)*n)))) := by
  apply sineIII_cancels K hK h hp hi
  intro t ht
  have hn : t ≠ 0 := by
    rintro rfl
    simp at ht
  exact (est t hn).map HarmonicData.model

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaErrors
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The weights can depend on the sample size. In particular this is uniform
    weighted cancellation, with no fixed weight sequence. -/
def WeightedZero (v : ℕ → E) : Prop :=
  ∀ w : ℕ → ℕ → ℂ, (∀ N n, ‖w N n‖ ≤ 1) →
    Tendsto (fun N : ℕ => (N:ℂ)⁻¹ • ∑ n ∈ range N, w N n • v n) atTop (𝓝 0)

omit [Fintype ι] in
theorem finite_switch {J : Type*} (v : J → ℕ → E) (s : Finset J)
    (hv : ∀ j ∈ s, WeightedZero (v j)) (c : ℕ → J) (hc : ∀ n, c n ∈ s) :
    WeightedZero (fun n => v (c n) n) := by
  intro w hw
  let u j N n := if j = c n then w N n else 0
  have hu (j : J) (N n : ℕ) : ‖u j N n‖ ≤ 1 := by
    unfold u
    split
    · exact hw N n
    · simp
  have ht := tendsto_finset_sum s (fun j hj => hv j hj (u j) (hu j))
  rw [sum_const_zero] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  rw [← Finset.smul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [sum_eq_single (c n) (fun j _ hj => by simp [u,hj]) (fun he => (he (hc n)).elim)]
  simp [u]

omit [Fintype ι] in
theorem floor_diff (x b B : ℝ) (hb : |b| ≤ B) :
    ⌊x+b⌋ - ⌊x⌋ ∈ Set.Icc (-⌈B⌉) ⌈B⌉ := by
  have hl : (⌊x⌋ - ⌈B⌉ : ℤ) ≤ ⌊x+b⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x, Int.le_ceil B, (abs_le.mp hb).1]
  have hu : ⌊x+b⌋ ≤ (⌊x⌋ + ⌈B⌉ : ℤ) := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_mono (add_le_add_left ((le_abs_self _).trans (hb.trans (Int.le_ceil _))) _)
  exact ⟨by omega,by omega⟩

/-- Last step of the weighted part of Theorem E. Any bounded error sequence
    can be absorbed by translating the inputs by constants and masking weights. -/
theorem bounded_errors (V : (ι → ℤ) → E) (F b : ι → ℕ → ℝ)
    (hb : ∀ i, ∃ B, ∀ n, |b i n| ≤ B)
    (h : ∀ c : ι → ℤ, WeightedZero (fun n => V (fun i => ⌊F i n⌋ + c i))) :
    WeightedZero (fun n => V (fun i => ⌊F i n + b i n⌋)) := by
  choose B hB using hb
  let c (n : ℕ) (i : ι) := ⌊F i n + b i n⌋ - ⌊F i n⌋
  have fs : {x : ι → ℤ | ∀ i, x i ∈ Set.Icc (-⌈B i⌉) ⌈B i⌉}.Finite :=
    Set.Finite.pi' (fun i => Set.finite_Icc _ _)
  have hs (n : ℕ) : c n ∈ fs.toFinset :=
    fs.mem_toFinset.mpr (fun i => floor_diff _ _ _ (hB i n))
  simpa [c] using finite_switch
    (fun (x : ι → ℤ) (n : ℕ) => V (fun i => ⌊F i n⌋ + x i)) fs.toFinset (fun x _ => h x) c hs

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaFreeze
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

/-- Diagonal choice of local window along a subsequence. At index r the
    window length is r and the ambient block has length at least r². -/
theorem slow_windows (L : ℕ → ℕ) (δ : ℕ → ℝ) (d : ℕ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ (∀ r, r^2 ≤ L (N r)) ∧
      Tendsto (fun r => |δ (N r)| * (r:ℝ)^d) atTop (𝓝 0) := by
  have h (r : ℕ) : ∃ n ≥ r, r^2 ≤ L n ∧ |δ n| * (r:ℝ)^d < (r+1:ℝ)⁻¹ := by
    have q := hd.abs.mul_const ((r:ℝ)^d)
    rw [abs_zero,zero_mul] at q
    exact ((eventually_ge_atTop r).and ((hL.eventually (eventually_ge_atTop (r^2))).and
      (q.eventually (gt_mem_nhds (by positivity : 0 < (r+1:ℝ)⁻¹))))).exists
  choose N hn hl hδ using h
  refine ⟨N,tendsto_atTop_mono hn tendsto_id,hl,?_⟩
  have hg : Tendsto (fun n : ℕ => (n+1:ℝ)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun r => (hδ r).le)

/-- Recenter first, then change the top coefficient. -/
def freeze (d : ℕ) (a x : ℝ) (p : ℝ[X]) : ℝ[X] :=
  taylor x p + C (a - p.coeff d) * X ^ d

theorem freeze_model (d : ℕ) (a x : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    (freeze d a x p).natDegree ≤ d ∧ (freeze d a x p).coeff d = a ∧
    ∀ (u H : ℝ), |u| ≤ H →
      |(freeze d a x p).eval u - p.eval (u+x)| ≤ |a - p.coeff d| * H^d := by
  unfold freeze
  refine ⟨?_,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_add,coeff_C_mul_X_pow,if_neg hn.ne',add_zero,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact hp.trans_lt hn)]
  · rw [coeff_add,coeff_C_mul_X_pow,if_pos rfl,taylor_top hp]
    ring
  · intro u H hu
    rw [eval_add,taylor_eval,eval_mul,eval_pow,eval_X,eval_C,add_sub_cancel_left,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu d) (abs_nonneg _)

/-- The coefficient replacement respects all linear relations when both the
    leading coefficient and the original model are assigned linearly. -/
theorem freeze_add (d : ℕ) (a b x : ℝ) (p q : ℝ[X]) :
    freeze d (a+b) x (p+q) = freeze d a x p + freeze d b x q := by
  simp only [freeze,map_add,coeff_add,map_sub]
  ring

theorem freeze_smul (d : ℕ) (a b x : ℝ) (p : ℝ[X]) :
    freeze d (b*a) x (b • p) = b • freeze d a x p := by
  simp only [freeze,map_smul,coeff_smul,smul_eq_mul]
  simp only [smul_eq_C_mul,map_mul,map_sub]
  ring

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaLeading
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem harmonic_deriv_twice (h : ι → ℕ) (t : ι → ℝ) :
    deriv (deriv (harmonics h t)) =
      harmonics h (fun i => t i * (-((h i:ℝ)^2))) := by
  have h₁ : deriv (harmonics h t) = fun x =>
      ∑ i, t i * (Real.cos (h i * x) * ((h i:ℝ)*1)) := by
    funext x
    exact (HasDerivAt.sum (u:=univ) (fun i _ =>
      (((hasDerivAt_id' x).const_mul (h i:ℝ)).sin.const_mul (t i)))).deriv
  rw [h₁]
  funext x
  have h₂ := (HasDerivAt.sum (u:=univ) (fun i _ =>
    ((((hasDerivAt_id' x).const_mul (h i:ℝ)).cos.mul_const ((h i:ℝ)*1)).const_mul (t i)))).deriv
  refine h₂.trans ?_
  unfold harmonics
  apply sum_congr rfl
  intro i _
  ring

theorem harmonic_even (h : ι → ℕ) (t : ι → ℝ) (d : ℕ) :
    iteratedDeriv (2*d) (harmonics h t) =
      harmonics h (fun i => t i * (-((h i:ℝ)^2))^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,show 2*d+2 = (2*d+1)+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ,ih,
      harmonic_deriv_twice]
    simp only [pow_succ,mul_assoc]

/-- Choosing the Taylor order even, the actual highest term from (17)
    has diffuse block coefficients. The proof computes the even derivative
    and checks that the associated weight vector cannot vanish. -/
theorem top_diffuse {b : ∀ N, Layout N} {μ : Measure ℝ} {ν : Measure Radii}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ] [NoAtoms ν]
    {z : ℕ → ℕ → Position} (law : CenterLaw b z μ ν)
    (h : ι → ℕ) (hp : ∀ i, 0 < h i) (hi : Function.Injective h)
    (t : ι → ℝ) (ht : t ≠ 0) (K : ℕ) (hk : 0 < K) (d : ℕ) :
    Diffuse b (fun N i => ((z N i).2:ℝ)^K / (2*d).factorial *
      iteratedDeriv (2*d) (harmonics h t) (z N i).1) := by
  let w (i : ι) := (t i * (-((h i:ℝ)^2))^d) / ((2*d).factorial:ℝ)
  have hw : w ≠ 0 := by
    intro he
    apply ht
    funext i
    have hn : (h i:ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
    have hf : ((2*d).factorial:ℝ) ≠ 0 := by positivity
    have hne : (-((h i:ℝ)^2))^d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hn))
    have hx := congrFun he i
    simpa [w, hf, hne,_root_.div_eq_zero_iff] using hx
  have hh : (fun N i => ((z N i).2:ℝ)^K / (2*d).factorial *
      iteratedDeriv (2*d) (harmonics h t) (z N i).1) =
      (fun N i => leading h w K (z N i)) := by
    funext N i
    rw [harmonic_even]
    unfold leading harmonics w
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  rw [hh]
  exact harmonic_diffuse law h hp hi w hw K hk

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaInterpolation
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- Both sine families have this form after taking a real linear combination. -/
def sinePhase (p : ℝ[X]) (h : ι → ℕ) (t : ι → ℝ) (n : ℕ) :=
  p.eval (n:ℝ) * harmonics h t n

/-- The polynomial part sees the actual step q, the angular part only the
    discrepancy from the chosen multiple of 2π. -/
def sineCurve (p : ℝ[X]) (h : ι → ℕ) (t : ι → ℝ) (s : Steps) (m : ℕ → ℤ)
    (N i : ℕ) (x : ℝ) :=
  let a := ((N + start (s.q N) (s.W N) i : ℕ) : ℝ)
  p.eval (a + s.q N * x) * harmonics h t (a + ((s.q N:ℝ) - m N * (2 * Real.pi)) * x)

theorem sineCurve_sample (p : ℝ[X]) (h : ι → ℕ) (t : ι → ℝ) (s : Steps) (m : ℕ → ℤ)
    (N i n : ℕ) :
    sinePhase p h t (N + (start (s.q N) (s.W N) i + s.q N*n)) =
      sineCurve p h t s m N i n := by
  unfold sineCurve sinePhase harmonics
  rw [← add_assoc]
  push_cast
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  refine (Real.sin_sub_int_mul_two_pi _ ((h j:ℤ)*m N*n)).symm.trans ?_
  congr 1
  push_cast
  ring

theorem sineCurve_smooth (p : ℝ[X]) (h : ι → ℕ) (t : ι → ℝ) (s : Steps) (m : ℕ → ℤ)
    (N i d : ℕ) :
    ContDiff ℝ ((d:ℕ)+1) (sineCurve p h t s m N i) := by
  have hp : ContDiff ℝ ((d:ℕ)+1) (fun x : ℝ => p.eval x) := by
    simp_rw [eval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
    exact ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_id.pow i))
  unfold sineCurve harmonics
  apply ContDiff.mul
  · exact hp.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  · apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul contDiff_id))).sin

/-- A scalar polynomial model for the two sine families from quantitative
    derivative bounds and distribution of progression centers. -/
theorem sine_model (p : ℝ[X]) (h : ι → ℕ) (t : ι → ℝ) (s : Steps) (m : ℕ → ℤ)
    {μ : Measure ℝ} {ν : Measure Radii}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ] [NoAtoms ν]
    {z : ℕ → ℕ → Position} (law : CenterLaw s.b z μ ν)
    (hp : ∀ i, 0 < h i) (hi : Function.Injective h) (ht : t ≠ 0)
    (K : ℕ) (hk : 0 < K) (D d : ℕ) (he : d+1 = 2*D)
    (B : ℕ → ℝ) (hb : ∀ N, 0 ≤ B N)
    (hd : ∀ N, ∀ i ∈ (s.b N).labels, ∀ x ∈ Set.Icc 0 (s.W N:ℝ),
      |iteratedDerivWithin ((d+1)+1) (sineCurve p h t s m N i) (Set.Icc 0 (s.W N:ℝ)) x| ≤ B N)
    (hlim : Tendsto (fun N => B N * (s.W N:ℝ)^((d+1)+1)) atTop (𝓝 0))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ i ∈ (s.b N).labels,
      |top (sineCurve p h t s m N i) (s.W N) (2*D) -
        ((z N i).2:ℝ)^K / (2*D).factorial *
        iteratedDeriv (2*D) (harmonics h t) (z N i).1| < ε) :
    Nonempty (PolynomialModel (sinePhase p h t)) := by
  apply Nonempty.map Jets.model
  refine ⟨⟨s,d,sineCurve p h t s m,B,fun _ => 0,?_,?_,hb,hd,?_,?_⟩⟩
  · intro N i _ n _
    rw [sineCurve_sample p h t s m N i n,sub_self,abs_zero]
  · exact fun N i _ => (sineCurve_smooth p h t s m N i (d+1)).contDiffOn
  · simpa using hlim.div_const ((d+1).factorial:ℝ)
  · simp only [he]
    exact (top_diffuse law h hp hi t ht K hk D).perturb hl

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaPi
section
open Real
noncomputable section
namespace Dynamics.Kuca

/-- The Diophantine hypothesis for the two sine families follows from
    an irrationality measure of π. Both signs and all integer approximants
    are allowed. The irrationality measure itself is an external input. -/
theorem diophantine_pi (K : ℕ) (B : ℝ) (hB : 0 < B)
    (measure : ∀ p q : ℤ, q ≠ 0 →
      B ≤ |(q:ℝ)| ^ K * |π - (p:ℝ) / q|) :
    ∃ c : ℝ, 0 < c ∧ ∀ h m : ℤ, h ≠ 0 →
      c ≤ |(h:ℝ)| ^ K * |(h:ℝ) / (2 * π) - m| := by
  let c := min (1 / (2*π)) (B / ((2:ℝ)^K * π))
  refine ⟨c,by unfold c; positivity,?_⟩
  intro h m hn
  have hc : c ≤ 1 / (2*π) := min_le_left _ _
  have hh : 1 ≤ |(h:ℝ)| := by
    exact_mod_cast (show 1 ≤ |h| from abs_pos.mpr hn)
  have hu : 1 ≤ |(h:ℝ)| ^ K := one_le_pow₀ hh
  have hw : |(h:ℝ)/(2*π)| = |(h:ℝ)|/(2*π) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*π)]
  by_cases hm : m = 0
  · rw [hm,Int.cast_zero,sub_zero,hw]
    exact hc.trans ((div_le_div_of_nonneg_right hh (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hu))
  have hm' : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| from abs_pos.mpr hm)
  by_cases he : |(h:ℝ)| ≤ |(m:ℝ)|
  · have h₀ : |(h:ℝ)| / (2*π) ≤ |(h:ℝ)| / 2 := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      linarith [two_le_pi]
    have h₁ : 1 / (2*π) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      linarith [two_le_pi]
    apply hc.trans
    apply le_trans _ (le_mul_of_one_le_left (abs_nonneg _) hu)
    have ht := abs_sub_abs_le_abs_sub (m:ℝ) ((h:ℝ)/(2*π))
    rw [abs_sub_comm,hw] at ht
    linarith
  have ht := measure h (2*m) (by omega)
  push_cast at ht
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow] at ht
  have iden : π * |(h:ℝ)/(2*π)-m| = |(m:ℝ)| * |π - (h:ℝ)/(2*m)| := by
    have h₁ (x : ℝ) : π * |x| = |π * x| := by rw [abs_mul,abs_of_pos pi_pos]
    rw [h₁, ← abs_mul]
    rw [← abs_neg ((m:ℝ) * _)]
    congr 1
    have hz : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
    ring
  apply (min_le_right _ _).trans
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^K * π)).mpr
  have hmK := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge he) K
  calc
    _ ≤ (2:ℝ)^K * |(m:ℝ)|^K * |π - (h:ℝ)/(2*m)| := ht
    _ ≤ (2:ℝ)^K * |(h:ℝ)|^K * (|(m:ℝ)| * |π - (h:ℝ)/(2*m)|) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmK (by positivity))
        (le_mul_of_one_le_left (abs_nonneg _) hm') (abs_nonneg _) (by positivity)
    _ = _ := by rw [← iden]; ring

end Dynamics.Kuca
end
end
