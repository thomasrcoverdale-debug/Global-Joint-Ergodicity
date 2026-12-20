import Dynamics.JRoundBase
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Group.AddCircle
import Dynamics.JRoundDense
import Dynamics.JRoundMetric
import Dynamics.JRoundNear
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Fourier.AddCircle
import Dynamics.JKernel
import Dynamics.JRotationPure
import Dynamics.JSpecPair
import Dynamics.JNarrow
import Dynamics.JSepBridge
import Dynamics.JSepCenterless
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Dynamics.JoinCore
import Dynamics.AdvanceLabelsCover
import Dynamics.AdvanceMarkedProjection
import Dynamics.AdvanceObstruction

-- Source module Dynamics.JRoundSep
section
/-! # Continuous characters separate the vertical torus
Coordinatewise characters apply to the real period M, including M = 1.
A single factor character separates any unequal pair in a product.
-/

noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip

theorem prod_separates {K L : Type} [CommGroup K] [CommGroup L]
    [TopologicalSpace K] [TopologicalSpace L]
    (h : separates K) (g : separates L) : separates (K × L) := by
  intro x y hxy
  by_cases hx : x.1 = y.1
  · obtain ⟨χ,hc,ne⟩ := g x.2 y.2 (fun hy => hxy (Prod.ext hx hy))
    exact ⟨χ.comp (MonoidHom.snd K L),hc.comp continuous_snd,ne⟩
  · obtain ⟨χ,hc,ne⟩ := h x.1 y.1 hx
    exact ⟨χ.comp (MonoidHom.fst K L),hc.comp continuous_fst,ne⟩

variable {J : Type}

theorem vert_separates (c : Coordinates J) (M : ℕ) [NeZero M] : separates (Vert c M) := by
  intro x y hxy
  have ne : Multiplicative.toAdd x ≠ Multiplicative.toAdd y :=
    fun h => hxy (Multiplicative.toAdd.injective h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hj
  let χ : Vert c M →* Circle := {
    toFun := fun z => AddCircle.toCircle (Multiplicative.toAdd z j k)
    map_one' := AddCircle.toCircle_zero
    map_mul' := fun _ _ => AddCircle.toCircle_add _ _ }
  refine ⟨χ,?_,?_⟩
  · exact AddCircle.continuous_toCircle.comp
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_toAdd))
  · intro eq
    exact hk (AddCircle.injective_toCircle (by exact_mod_cast NeZero.ne M : (M:ℝ) ≠ 0) eq)

theorem vert_iso [Fintype J] (c : Coordinates J) (M : ℕ) [NeZero M]
    (t x y : Vert c M) : dist (t*x) (t*y) = dist x y := by
  change dist (t.toAdd + x.toAdd) (t.toAdd + y.toAdd) = dist x.toAdd y.toAdd
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub]

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JRoundWalk
section
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
variable {J : Type} [Fintype J]
open scoped Classical

theorem single_slot {B : Type} [CommGroup B] (b : B) (s : ι ⊕ ι) (n : PairTimes ι) :
    ((∏ i, (if s = Sum.inl i then b else 1) ^ n.1 i) *
      (∏ i, (if s = Sum.inr i then b else 1) ^ n.2 i)) = b ^ slot n s := by
  cases s <;> simp [slot, ite_pow]

def vertKey (c : Coordinates J) (M : ℕ) (e : J ↪ ι ⊕ ι) (s : ι ⊕ ι) : Vert c M :=
  Multiplicative.ofAdd (fun j i => if e j = s then
    ((c.θ j i / (c.q j:ℝ) : ℝ) : AddCircle (M:ℝ)) else 0)

omit [Fintype J] in
theorem walk_vert (c : Coordinates J) (M : ℕ) (e : J ↪ ι ⊕ ι) (n : PairTimes ι) :
    walk (fun i => vertKey c M e (.inl i)) (fun i => vertKey c M e (.inr i)) n =
      vertWalk c M e n := by
  apply Multiplicative.toAdd.injective
  funext j l
  let f : Vert c M →* Multiplicative (AddCircle (M:ℝ)) := {
    toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x j l)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  apply Multiplicative.ofAdd.injective
  change f (walk (fun i => vertKey c M e (.inl i)) (fun i => vertKey c M e (.inr i)) n) = f (vertWalk c M e n)
  have h (s : ι ⊕ ι) : f (vertKey c M e s) =
      if e j = s then Multiplicative.ofAdd ((c.θ j l / (c.q j:ℝ) : ℝ) : AddCircle (M:ℝ))
        else 1 := by by_cases hz : e j = s <;> simp [f,vertKey,hz]
  have g (x : ℝ) (a : ℤ) :
      (Multiplicative.ofAdd (x : AddCircle (M:ℝ))) ^ a =
        Multiplicative.ofAdd (((a:ℝ) * x : ℝ) : AddCircle (M:ℝ)) := by
    change Multiplicative.ofAdd (a • (x : AddCircle (M:ℝ))) = _
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [walk,map_mul,map_prod,map_prod]
  simp only [map_zpow,h]
  change _ = Multiplicative.ofAdd ((((readSlots e n j : ℝ) * (c.θ j l / (c.q j:ℝ))) : ℝ) : AddCircle (M:ℝ))
  rw [single_slot, g]; rfl

def roundKey (c : Coordinates J) (M : ℕ) (e : J ↪ ι ⊕ ι) (s : ι ⊕ ι) :=
  (keys (mods c M) e s,vertKey c M e s)

omit [Fintype J] in
theorem walk_full (c : Coordinates J) (M : ℕ) (e : J ↪ ι ⊕ ι) (n : PairTimes ι) :
    walk (fun i => roundKey c M e (.inl i)) (fun i => roundKey c M e (.inr i)) n =
      (addrWalk c M e n, vertWalk c M e n) := by
  apply Prod.ext
  · change MonoidHom.fst (Res (mods c M)) (Vert c M) (walk (fun i => roundKey c M e (.inl i)) (fun i => roundKey c M e (.inr i)) n) = _
    simp only [walk,map_mul,map_prod,map_zpow]
    exact funext (walk_residue (mods c M) e n)
  · change MonoidHom.snd (Res (mods c M)) (Vert c M) (walk (fun i => roundKey c M e (.inl i)) (fun i => roundKey c M e (.inr i)) n) = _
    simp only [walk,map_mul,map_prod,map_zpow]
    exact walk_vert c M e n

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JRound
section
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
variable {J : Type} [Fintype J]
open scoped Classical


set_option maxHeartbeats 800000 in
theorem lattice_rotation (c : Coordinates J) (e : J ↪ ι ⊕ ι) : LatticeRotation c e := by
  intro H _ _ q _
  let M := Fintype.card H
  letI : NeZero M := ⟨Fintype.card_pos.ne'⟩
  letI : ∀ j, NeZero (mods c M j) := fun j =>
    ⟨(Nat.mul_pos (show 0 < (c.q j).toNat by have := c.pos j; omega) Fintype.card_pos).ne'⟩
  let R := Res (mods c M)
  letI : MetricSpace R := unitDiscrete R
  letI : DiscreteTopology R := Finite.instDiscreteTopology
  letI : IsTopologicalGroup R := {
    continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
  letI : CompactSpace (Vert c M) := vert_compact c M
  let K := R × Vert c M
  let w : Grid c → K := fun v => (address c (mods c M) v, vertCenter c M v)
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,
    (fun i => roundKey c M e (.inl i)),(fun i => roundKey c M e (.inr i)), w,
    prod_separates (res_separates (mods c M)) (vert_separates c M),?_,?_,?_,?_,?_⟩
  · rw [show walk (fun i => roundKey c M e (.inl i)) (fun i => roundKey c M e (.inr i)) =
        (fun n => (addrWalk c M e n,vertWalk c M e n)) from funext (walk_full c M e)]
    exact round_dense c M e
  · intro t x y
    rw [Prod.dist_eq,Prod.dist_eq]
    exact congrArg₂ max (unitDiscrete_left R t.1 x.1 y.1) (vert_iso c M t.2 x.2 y.2)
  · intro u v
    exact Prod.ext (address_shift c (mods c M) u v) (vert_shift c M u v)
  · intro u v h
    rw [Prod.dist_eq,max_lt_iff] at h
    exact rounded_centers_separate c q u v (unitDiscrete_lt R _ _ h.1) (vert_close c M u v h.2)
  · intro n v h
    rw [walk_full,Prod.dist_eq,max_lt_iff]
    have eq : addrWalk c M e n = address c (mods c M) v := by
      funext j
      simp only [addrWalk,h.1]
      rfl
    refine ⟨?_, vert_near c M e n v h⟩
    change dist (addrWalk c M e n) (address c (mods c M) v) < _
    rw [eq,dist_self]
    norm_num

theorem boxes (c : Coordinates J) (e : J ↪ ι ⊕ ι) : Boxes c e :=
  boxes_of_lattice_rotation c e (lattice_rotation c e)
end Dynamics.JointRotation
end
end

-- Source module Dynamics.JKucaVdc
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

/-- Mean on a finite block. -/
def mean (N : ℕ) (x : ℕ → ℂ) : ℂ := (∑ n ∈ range N, x n) / (N : ℂ)

theorem mean_sum {ι : Type} (s : Finset ι) (x : ι → ℕ → ℂ) (N : ℕ) :
    mean N (fun n => ∑ i ∈ s, x i n) = ∑ i ∈ s, mean N (x i) := by
  unfold mean
  rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]

theorem mean_norm (N : ℕ) (x : ℕ → ℂ) :
    ‖mean N x‖ ^ 2 ≤ ‖mean N (fun n => x n * conj (x n))‖ := by
  by_cases hn : N = 0
  · simp [mean, hn]
  have hp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have cs := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun i => ‖x i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range] at cs
  have ht := sq_le_sq' (by exact (neg_nonpos.mpr (sum_nonneg
    (fun i (_ : i ∈ range N) => norm_nonneg (x i)))).trans (norm_nonneg _)) (norm_sum_le (range N) x)
  have h₀ : 0 ≤ ∑ n ∈ range N, ‖x n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [mean, norm_div, Complex.norm_natCast, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
  rw [div_pow, div_le_div_iff₀ (by positivity) hp]
  calc
    _ ≤ (N * ∑ n ∈ range N, ‖x n‖ ^ 2) * N := mul_le_mul_of_nonneg_right (ht.trans cs) hp.le
    _ = _ := by ring

theorem mean_translate_bound (N i : ℕ) (x : ℕ → ℂ) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ‖mean N (fun n => x (n + i)) - mean N x‖ ≤ (2 * i : ℝ) / N := by
  have h : ∑ n ∈ range N, x (n + i) - ∑ n ∈ range N, x n =
      ∑ k ∈ range i, x (N + k) - ∑ k ∈ range i, x k := by
    have h' : ∑ n ∈ range (i + N), x n = ∑ n ∈ range (N + i), x n := by rw [add_comm i N]
    rw [sum_range_add, sum_range_add, add_comm] at h'
    simp_rw [add_comm i] at h'
    rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
  have ht (a : ℕ) : ‖∑ k ∈ range i, x (a + k)‖ ≤ (i : ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := range i) (fun k _ => hx (a + k))
  simp only [mean, ← sub_div, norm_div, Complex.norm_natCast, h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ht N) (by simpa using ht 0))

variable {L : ℕ → ℕ} {x : ℕ → ℕ → ℂ}

theorem mean_translate (hL : Tendsto L atTop atTop) (hx : ∀ m n, ‖x m n‖ ≤ 1) (i : ℕ) :
    Tendsto (fun m => mean (L m) (fun n => x m (n + i)) - mean (L m) (x m)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL))
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun m => mean_translate_bound _ i _ (hx m))

/-- A triangular array lies asymptotically orthogonal to the constants
    if its block means are reproduced by arbitrarily many asymptotically
    orthogonal arrays of phases. -/
theorem orthogonal_means (hL : Tendsto L atTop atTop)
    (B : ℕ → ℕ → ℕ → ℂ) (hB : ∀ i m n, ‖B i m n‖ = 1)
    (hs : ∀ i, Tendsto (fun m => mean (L m) (B i m) - mean (L m) (x m)) atTop (𝓝 0))
    (hd : ∀ i j : ℕ, i ≠ j → Tendsto
      (fun m => mean (L m) (fun n => B i m n * conj (B j m n))) atTop (𝓝 0)) :
    Tendsto (fun m => mean (L m) (x m)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H,hH⟩ := exists_nat_gt (8 / ε^2)
  have hH' : 0 < (H : ℝ) := lt_trans (by positivity) hH
  have high := (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp hH
  let b (m n : ℕ) := ∑ i ∈ range H, B i m n
  have ht : Tendsto (fun m => mean (L m) (b m) - H * mean (L m) (x m)) atTop (𝓝 0) := by
    have q := tendsto_finset_sum (range H)
        (fun i _ => hs i)
    simp only [sum_const_zero, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at q
    simpa only [b, mean_sum (range H) (fun i n => B i _ n)] using q
  have hterm (i j : ℕ) : Tendsto
      (fun m => mean (L m) (fun n => B i m n * conj (B j m n))) atTop
      (𝓝 (if i = j then 1 else 0)) := by
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hL.eventually (eventually_gt_atTop 0)] with m hm
      simp [mean, Complex.mul_conj, Complex.normSq_eq_norm_sq, hB, hm.ne']
    · rw [if_neg he]
      exact hd _ _ he
  have he : Tendsto (fun m => mean (L m) (fun n => b m n * conj (b m n))) atTop (𝓝 (H:ℂ)) := by
    have q := tendsto_finset_sum (range H) (fun i _ => tendsto_finset_sum (range H)
        (fun j _ => hterm i j))
    have ha : ∑ i ∈ range H, ∑ j ∈ range H, (if i = j then (1:ℂ) else 0) = (H:ℂ) := by
      calc
        _ = ∑ _ ∈ range H, (1:ℂ) := by
          apply sum_congr rfl
          intro i hi
          simp [hi]
        _ = _ := by simp
    rw [ha] at q
    refine q.congr' (Eventually.of_forall fun m => ?_)
    symm
    simp only [b, map_sum]
    simp_rw [sum_mul, mul_sum]
    rw [mean_sum (range H) (fun i n => ∑ j ∈ range H, B i m n*conj (B j m n))]
    exact sum_congr rfl fun i _ => mean_sum (range H) (fun j n => B i m n*conj (B j m n)) _
  have h₂ : ‖(H:ℂ)‖ < 2 * H := by rw [Complex.norm_natCast]; linarith
  filter_upwards [he.norm.eventually (gt_mem_nhds h₂),
     ht.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < H * ε / 2 by rw [norm_zero]; positivity))]
      with m h1 h2
  have hc : ‖mean (L m) (b m)‖ ^ 2 < 2 * H := lt_of_le_of_lt (mean_norm _ _) h1
  have hc' : ‖mean (L m) (b m)‖ < H * ε / 2 := by
    nlinarith [mul_lt_mul_of_pos_left high hH', norm_nonneg (mean (L m) (b m)),mul_pos hH' hε]
  have hi := norm_sub_norm_le (H * mean (L m) (x m)) (mean (L m) (b m))
  rw [norm_sub_rev,norm_mul, Complex.norm_natCast] at hi
  change ‖mean (L m) (b m) - H * mean (L m) (x m)‖ < H * ε / 2 at h2
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left (by linarith : (H:ℝ) * ‖mean (L m) (x m)‖ < H * ε) hH'.le

/-- Triangular-array van der Corput lemma with unrestricted growing block lengths.
    No uniformity in the fixed shifts is needed. -/
theorem van_der_corput (hL : Tendsto L atTop atTop) (hx : ∀ m n, ‖x m n‖ = 1)
    (hd : ∀ i j : ℕ, i ≠ j → Tendsto
      (fun m => mean (L m) (fun n => x m (n+i) * conj (x m (n+j)))) atTop (𝓝 0)) :
    Tendsto (fun m => mean (L m) (x m)) atTop (𝓝 0) := by
  exact orthogonal_means hL (fun i m n => x m (n+i)) (fun _ m _ => hx m _)
    (mean_translate hL (fun m n => (hx m n).le)) hd

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaWeyl
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

/-- Additive character with period 1, used both before and after taking floors. -/
def wave (x : ℝ) : ℂ := Complex.exp (x * (2 * (Real.pi : ℂ) * Complex.I))

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  rw [← mul_assoc, show (x:ℂ) * (2 * (Real.pi:ℂ)) = ((x * (2*Real.pi) : ℝ):ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem wave_irr {x : ℝ} (h : Irrational x) : wave x ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  apply h.ne_int n
  exact Complex.ofReal_injective (by push_cast; exact mul_right_cancel₀ hπ hn)

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_sub (x y : ℝ) : wave (x - y) = wave x * conj (wave y) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_ofNat]
  ring

theorem taylor_top {d : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ d) (i : ℝ) :
    (taylor i p).coeff d = p.coeff d := by
  have hc : (hasseDeriv d p).natDegree = 0 := by
    have hi := natDegree_hasseDeriv_le p d
    omega
  rw [taylor_coeff, eq_C_of_natDegree_eq_zero hc, eval_C, hasseDeriv_coeff]
  simp [map_ofNat]

theorem taylor_subtop {d : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ d + 1) (i : ℝ) :
    (taylor i p).coeff d = p.coeff d + p.coeff (d+1) * (d+1:ℕ) * i := by
  have hc : (hasseDeriv d p).natDegree < 2 := by
    have hi := natDegree_hasseDeriv_le p d
    omega
  rw [taylor_coeff, eval_eq_sum_range' hc, sum_range_succ, sum_range_one,
    hasseDeriv_coeff, hasseDeriv_coeff]
  simp [add_comm 1 d, Nat.choose_succ_self_right, mul_comm]

theorem taylor_sub_degree {d : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ d + 1) (i j : ℝ) :
    (taylor i p - taylor j p).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  rw [coeff_sub, taylor_top (h.trans hN) i, taylor_top (h.trans hN) j, sub_self]

variable {L : ℕ → ℕ} {a : ℝ}

theorem weyl_linear (hL : Tendsto L atTop atTop) (ha : Irrational a)
    (P : ℕ → ℝ[X]) (hP : ∀ m, (P m).natDegree ≤ 1) (haP : ∀ m, (P m).coeff 1 = a) :
    Tendsto (fun m => mean (L m) (fun n => wave ((P m).eval n))) atTop (𝓝 0) := by
  let x (m n : ℕ) := wave ((P m).eval n)
  have hx (m n : ℕ) : x m (n+1) = x m n * wave a := by
    have he (r : ℝ) : (P m).eval r = (P m).coeff 0 + a * r := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hP m)), sum_range_succ, sum_range_one, haP]
      simp
    unfold x
    rw [he, he, ← wave_add]
    congr 1
    push_cast
    ring
  have ht := mean_translate hL (x := x) (fun m n => (wave_norm _).le) 1
  have hw := sub_ne_zero.mpr (wave_irr ha)
  have ht' := ht.div_const (wave a - 1)
  rw [zero_div] at ht'
  refine ht'.congr' (Eventually.of_forall fun m => ?_)
  change (mean (L m) (fun n => x m (n+1)) - mean (L m) (x m)) / (wave a - 1) = mean (L m) (x m)
  simp only [mean, hx, ← sum_mul]
  rw [div_eq_iff hw]
  ring

/-- Weyl cancellation uniformly over all lower coefficients. Both the block length and
    the polynomial may vary with the outer index. Only the top coefficient is fixed. -/
theorem weyl_uniform (hL : Tendsto L atTop atTop) (d : ℕ) (ha : Irrational a)
    (P : ℕ → ℝ[X]) (hP : ∀ m, (P m).natDegree ≤ d+1) (haP : ∀ m, (P m).coeff (d+1) = a) :
    Tendsto (fun m => mean (L m) (fun n => wave ((P m).eval n))) atTop (𝓝 0) := by
  induction d generalizing a P with
  | zero => exact weyl_linear hL ha P hP haP
  | succ d ih =>
    apply van_der_corput hL (fun _ _ => wave_norm _)
    intro i j hij
    let Q (m : ℕ) := taylor (i:ℝ) (P m) - taylor (j:ℝ) (P m)
    have ht : Irrational (a * (↑(d+2) : ℝ) * ((i:ℤ)-j:ℤ)) :=
      (ha.mul_natCast (by omega : d+2 ≠ 0)).mul_intCast (by omega)
    have hc (m : ℕ) : (Q m).coeff (d+1) = a * (↑(d+2) : ℝ) * ((i:ℤ)-j:ℤ) := by
      unfold Q
      rw [coeff_sub, taylor_subtop (hP m), taylor_subtop (hP m), haP]
      push_cast
      ring
    have ht' := ih ht Q (fun m => taylor_sub_degree (hP m) _ _) hc
    simpa only [Q, eval_sub, taylor_eval, wave_sub, Nat.cast_add] using ht'

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaApproach
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca
variable {L : ℕ → ℕ} {a : ℝ}
theorem weyl_approach_linear (hL : Tendsto L atTop atTop) (ha : Irrational a)
    (P : ℕ → ℝ[X]) (hP : ∀ m, (P m).natDegree ≤ 1) (haP : Tendsto (fun m => (P m).coeff 1) atTop (𝓝 a)) :
    Tendsto (fun m => mean (L m) (fun n => wave ((P m).eval n))) atTop (𝓝 0) := by
  let x (m n : ℕ) := wave ((P m).eval n)
  have hx (m n : ℕ) : x m (n+1) = x m n * wave ((P m).coeff 1) := by
    have he (r : ℝ) : (P m).eval r = (P m).coeff 0 + (P m).coeff 1 * r := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hP m)), sum_range_succ, sum_range_one]
      simp
    unfold x
    rw [he, he, ← wave_add]
    congr 1
    push_cast
    ring
  have ht := mean_translate hL (x := x) (fun m n => (wave_norm _).le) 1
  have hw := sub_ne_zero.mpr (wave_irr ha)
  have hw' : Tendsto (fun m => wave ((P m).coeff 1) - 1) atTop (𝓝 (wave a - 1)) :=
    ((Complex.continuous_exp.continuousAt.tendsto).comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp haP).mul_const _)).sub tendsto_const_nhds
  have ht' := ht.div hw' hw
  rw [zero_div] at ht'
  refine ht'.congr' ?_
  filter_upwards [hw'.eventually (eventually_ne_nhds hw)] with m hne
  change (mean (L m) (fun n => x m (n+1)) - mean (L m) (x m)) / (wave ((P m).coeff 1) - 1) = mean (L m) (x m)
  simp only [mean, hx, ← sum_mul]
  rw [div_eq_iff hne]
  ring

/-- Weyl cancellation uniformly over all lower coefficients. Both the block length and
    the polynomial may vary with the outer index. The top coefficient need only converge to an irrational limit. -/
theorem weyl_approach (hL : Tendsto L atTop atTop) (d : ℕ) (ha : Irrational a)
    (P : ℕ → ℝ[X]) (hP : ∀ m, (P m).natDegree ≤ d+1) (haP : Tendsto (fun m => (P m).coeff (d+1)) atTop (𝓝 a)) :
    Tendsto (fun m => mean (L m) (fun n => wave ((P m).eval n))) atTop (𝓝 0) := by
  induction d generalizing a P with
  | zero => exact weyl_approach_linear hL ha P hP haP
  | succ d ih =>
    apply van_der_corput hL (fun _ _ => wave_norm _)
    intro i j hij
    let Q (m : ℕ) := taylor (i:ℝ) (P m) - taylor (j:ℝ) (P m)
    have ht : Irrational (a * (↑(d+2) : ℝ) * ((i:ℤ)-j:ℤ)) :=
      (ha.mul_natCast (by omega : d+2 ≠ 0)).mul_intCast (by omega)
    have hc : Tendsto (fun m => (Q m).coeff (d+1)) atTop
        (𝓝 (a * (↑(d+2) : ℝ) * ((i:ℤ)-j:ℤ))) := by
      refine ((haP.mul_const _).mul_const _).congr' (Eventually.of_forall fun m => ?_)
      dsimp only [Q]
      rw [coeff_sub, taylor_subtop (hP m), taylor_subtop (hP m)]
      push_cast
      ring
    have ht' := ih ht Q (fun m => taylor_sub_degree (hP m) _ _) hc
    simpa only [Q, eval_sub, taylor_eval, wave_sub, Nat.cast_add] using ht'

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaBlocks
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

theorem mean_estimate {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (f : ℕ → ℂ)
    (h : ∀ n < N, ‖f n‖ ≤ δ) : ‖mean N f‖ ≤ δ := by
  rw [mean, norm_div, Complex.norm_natCast]
  by_cases hn : N = 0
  · simpa [hn] using hδ
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < N)).mpr
  apply (norm_sum_le _ _).trans
  simpa [mul_comm] using sum_le_sum (s := range N) (fun n hn => h n (mem_range.mp hn))

/-- A varying polynomial fit is sufficient for scalar cancellation.
    The leading coefficient need not be exactly frozen. -/
theorem weyl_approximation {L : ℕ → ℕ} {a : ℝ}
    (hL : Tendsto L atTop atTop) (d : ℕ) (ha : Irrational a)
    (P : ℕ → ℝ[X]) (hP : ∀ m, (P m).natDegree ≤ d+1)
    (haP : Tendsto (fun m => (P m).coeff (d+1)) atTop (𝓝 a)) (f : ℕ → ℕ → ℝ)
    (herr : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ n < L m, |f m n - (P m).eval (n:ℝ)| < δ) :
    Tendsto (fun m => mean (L m) (fun n => wave (f m n))) atTop (𝓝 0) := by
  have ht := weyl_approach hL d ha P hP haP
  rw [Metric.tendsto_nhds]
  intro ε he
  have hw : ContinuousAt wave 0 := by unfold wave; fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hw (ε/2) (half_pos he)
  filter_upwards [herr δ hδ, Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with m hm hw'
  let g (n : ℕ) := wave (f m n) - wave ((P m).eval (n:ℝ))
  have hu (n : ℕ) (hn : n < L m) : ‖g n‖ ≤ ε / 2 := by
    have hh := h (x:=f m n - (P m).eval (n:ℝ)) (by simpa [Real.dist_eq] using hm n hn)
    rw [dist_eq_norm, show wave 0 = 1 by simp [wave]] at hh
    have hi := mul_le_mul_of_nonneg_right hh.le (norm_nonneg (wave ((P m).eval (n:ℝ))))
    rw [← norm_mul, sub_mul, one_mul, ← wave_add, sub_add_cancel,
      wave_norm ((P m).eval (n:ℝ)), mul_one] at hi
    exact hi
  have hc := mean_estimate (half_pos he).le g hu
  simp only [g,mean,sum_sub_distrib,sub_div] at hc
  apply lt_of_le_of_lt (dist_triangle _ (mean (L m) (fun n => wave ((P m).eval (n:ℝ)))) _)
  rw [dist_eq_norm]
  exact (add_lt_add_of_le_of_lt hc hw').trans_eq (add_halves _)

/-- A finite disjoint block layout in a sample of length N. -/
structure Layout (N : ℕ) where
  labels : Finset ℕ
  width : ℕ
  loc : ℕ × ℕ → ℕ
  inside : ∀ p ∈ labels ×ˢ range width, loc p < N
  inj : Set.InjOn loc ↑(labels ×ˢ range width)

namespace Layout
variable {N : ℕ} (b : Layout N)
def points := (b.labels ×ˢ range b.width).image b.loc
def rest := range N \ b.points
def block (f : ℕ → ℂ) (i : ℕ) := mean b.width (fun n => f (b.loc (i,n)))
def bad (f : ℕ → ℂ) (δ : ℝ) := b.labels.filter (fun i => δ ≤ ‖b.block f i‖)

theorem pts : b.points ⊆ range N := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (b.inside _ hp)

theorem bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖mean N f‖ ≤ (b.rest.card : ℝ) / N +
      ((b.bad f δ).card : ℝ) * b.width / N + δ := by
  by_cases hN : N = 0
  · simpa [mean,hN] using hδ
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hc : b.labels.card * b.width ≤ N := by
    simpa only [points,card_image_of_injOn b.inj, card_product,card_range] using card_le_card b.pts
  have hc' : (b.labels.card : ℝ) * b.width ≤ N := by exact_mod_cast hc
  have hr : ‖∑ n ∈ b.rest, f n‖ ≤ b.rest.card := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := b.rest) (fun i _ => hf i)
  have he (i : ℕ) : ‖∑ n ∈ range b.width, f (b.loc (i,n))‖ = ‖b.block f i‖ * b.width := by
    by_cases hw : b.width = 0
    · simp [hw]
    rw [block,mean,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ (by exact_mod_cast hw)]
  have hi : ‖∑ n ∈ b.points, f n‖ ≤
      (b.bad f δ).card * (b.width:ℝ) + δ*N := by
    rw [points,sum_image b.inj,sum_product]
    apply (norm_sum_le _ _).trans
    simp_rw [he]
    rw [← sum_filter_add_sum_filter_not b.labels (fun i => δ ≤ ‖b.block f i‖)]
    apply add_le_add
    · have hu (i : ℕ) : ‖b.block f i‖ ≤ 1 :=
        mean_estimate zero_le_one _ (fun n _ => hf _)
      simpa [bad] using sum_le_sum (s:= b.bad f δ) (fun i _ =>
        mul_le_mul_of_nonneg_right (hu i) (Nat.cast_nonneg (α:=ℝ) b.width))
    · let C := b.labels.filter (fun i => ¬δ ≤ ‖b.block f i‖)
      have hn : (C.card:ℝ) ≤ b.labels.card := by exact_mod_cast card_le_card (filter_subset _ _)
      calc
        _ ≤ ∑ _ ∈ C, δ * b.width := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (not_le.mp (mem_filter.mp hi).2).le (by positivity)
        _ = δ * (C.card * (b.width:ℝ)) := by rw [sum_const,nsmul_eq_mul]; ring
        _ ≤ δ * N := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans hc') hδ
  rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ hp, ← sum_sdiff b.pts]
  apply (norm_add_le _ _).trans
  exact (add_le_add hr hi).trans_eq (by field_simp;ring)

end Layout
end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaShells
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

/-- The scalar local approximation hypothesis needed in the Fourier part of
    Theorem E. This only mentions real polynomial fits, not cancellation.
    No rate is imposed on convergence of the highest coefficient. -/
structure PolynomialModel (f : ℕ → ℝ) where
  b : ∀ N, Layout N
  grows : Tendsto (fun N => (b N).width) atTop atTop
  covers : Tendsto (fun N => ((b N).rest.card : ℝ) / N) atTop (𝓝 0)
  select : ∀ (G : ℕ → Finset ℕ), (∀ N, G N ⊆ (b N).labels) →
    ∀ δ : ℝ, 0 < δ → (∃ᶠ N in atTop, δ ≤ ((G N).card:ℝ) * (b N).width / N) →
    ∃ (M i : ℕ → ℕ) (P : ℕ → ℝ[X]) (d : ℕ) (a : ℝ),
      Tendsto M atTop atTop ∧ (∀ m, i m ∈ G (M m)) ∧ Irrational a ∧
      (∀ m, (P m).natDegree ≤ d+1) ∧
      Tendsto (fun m => (P m).coeff (d+1)) atTop (𝓝 a) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ n < (b (M m)).width,
        |f (M m + (b (M m)).loc (i m,n)) - (P m).eval (n:ℝ)| < ε)

theorem PolynomialModel.shell {f : ℕ → ℝ} (A : PolynomialModel f) :
    Tendsto (fun N => mean N (fun n => wave (f (N+n)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let u (N n : ℕ) := wave (f (N+n))
  let B (N : ℕ) := (A.b N).bad (u N) (ε/3)
  have hb : ∀ᶠ N in atTop, ((B N).card:ℝ) * (A.b N).width / N < ε/3 := by
    by_contra h
    have hf : ∃ᶠ N in atTop, ε/3 ≤ ((B N).card:ℝ) * (A.b N).width / N :=
      fun nh => h (nh.mono fun _ hn => lt_of_not_ge hn)
    obtain ⟨M,i,P,d,a,hM,hi,ha,hP,hc,herr⟩ :=
      A.select B (fun _ => filter_subset _ _) (ε/3) (by positivity) hf
    have ht := weyl_approximation (A.grows.comp hM) d ha P hP hc
      (fun m n => f (M m + (A.b (M m)).loc (i m,n))) herr
    obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp ht (ε/3) (by positivity)).exists
    rw [dist_zero_right] at hm
    exact (not_le.mpr hm) (mem_filter.mp (hi m)).2
  filter_upwards [hb,A.covers.eventually (gt_mem_nhds (by positivity : 0 < ε/3))] with N h h'
  rw [dist_zero_right]
  apply lt_of_le_of_lt ((A.b N).bound (u N) (fun n => (wave_norm _).le) (ε/3) (by positivity))
  change ((A.b N).rest.card:ℝ) / N < ε/3 at h'
  unfold B at h
  linarith

/-- From cancellation on all dyadic shells to arbitrary initial segments. -/
theorem shells_to_prefix (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1)
    (ht : Tendsto (fun N => mean N (fun n => u (N + n))) atTop (𝓝 0)) :
    Tendsto (fun N => mean N u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (ε/4) (by positivity))
  obtain ⟨D,hD⟩ := exists_nat_gt (4/ε)
  let C := K + D + 1
  have hp (N : ℕ) : ‖∑ n ∈ range N, u n‖ ≤ (2:ℝ) * C + ε/2 * N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hn : N ≤ 2 * C
      · have h : ‖∑ n ∈ range N, u n‖ ≤ (N:ℝ) := by
          apply (norm_sum_le _ _).trans
          simpa using sum_le_sum (s := range N) (fun i _ => hu i)
        have hd : (N:ℝ) ≤ 2 * C := by exact_mod_cast hn
        exact h.trans (hd.trans (le_add_of_nonneg_right (by positivity)))
      let M := N / 2
      have hm : M < N := by unfold M; omega
      have hk : K ≤ M := by unfold M; unfold C at hn; omega
      have hd : D ≤ M := by unfold M; unfold C at hn; omega
      have hm' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by unfold M; omega)
      have hc : 4 < (M:ℝ) * ε := (div_lt_iff₀ he).mp
        (hD.trans_le (Nat.cast_le.mpr hd))
      have hs := hK M hk
      rw [dist_zero_right,mean,norm_div,Complex.norm_natCast,div_lt_iff₀ hm'] at hs
      have hx : (M:ℝ) + M ≤ N := by exact_mod_cast (show M+M ≤ N by unfold M; omega)
      have hb : ‖∑ n ∈ range (M+M), u n‖ ≤ (2:ℝ)*C + ε/2 * N - 1 := by
        rw [sum_range_add]
        apply (norm_add_le _ _).trans
        nlinarith [ih M hm,mul_le_mul_of_nonneg_left hx he.le]
      rcases (show N = M + M ∨ N = M + M + 1 by unfold M; omega) with h | h
      · exact (congrArg (fun k => ‖∑ n ∈ range k, u n‖) h).le.trans
          (hb.trans (sub_le_self _ zero_le_one))
      · have hd' := (congrArg (fun k => ‖∑ n ∈ range k, u n‖) h).le
        rw [sum_range_succ] at hd'
        exact hd'.trans ((norm_add_le _ _).trans ((add_le_add hb (hu _)).trans_eq
          (sub_add_cancel _ _)))
  have hs : Tendsto (fun N : ℕ => (2:ℝ)*C / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hs.eventually (gt_mem_nhds (half_pos he))] with N hn hh
  have hp' : (0:ℝ) < N := by exact_mod_cast hn
  rw [dist_zero_right,mean,norm_div,Complex.norm_natCast,div_lt_iff₀ hp']
  change (2:ℝ)*C/N < ε/2 at hh
  rw [div_lt_iff₀ hp'] at hh
  linarith [hp N]

theorem PolynomialModel.cancellation {f : ℕ → ℝ} (A : PolynomialModel f) :
    Tendsto (fun N => mean N (fun n => wave (f n))) atTop (𝓝 0) :=
  shells_to_prefix _ (fun _ => (wave_norm _).le) A.shell

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaFloor
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

theorem fourier_eq (m : ℤ) (x : ℝ) :
    fourier m (x : AddCircle (1:ℝ)) = wave (m * x) := by
  rw [fourier_coe_apply, wave]
  push_cast
  congr 1
  ring

/-- Fourier approximation in a twisted average. -/
theorem weighted_continuous (s : ℕ → ℝ) (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ = 1)
    (h : ∀ m : ℤ, Tendsto (fun N => mean N (fun n => v n * wave (m * s n))) atTop (𝓝 0))
    (g : C(AddCircle (1:ℝ), ℂ)) :
    Tendsto (fun N => mean N (fun n => v n * g (s n : AddCircle (1:ℝ)))) atTop (𝓝 0) := by
  let A := Submodule.span ℂ (Set.range (@fourier 1))
  have hp (f : C(AddCircle (1:ℝ), ℂ)) (hf : f ∈ A) :
      Tendsto (fun N => mean N (fun n => v n * f (s n : AddCircle (1:ℝ)))) atTop (𝓝 0) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m,rfl⟩ := hf
      simpa only [fourier_eq] using h m
    | zero => simp [mean]
    | add f g _ _ hf hg =>
      simpa only [ContinuousMap.add_apply, mul_add, mean, sum_add_distrib, add_div, zero_add]
        using hf.add hg
    | smul a f _ hf =>
      have h' := hf.const_mul a
      rw [mul_zero] at h'
      refine h'.congr' (Eventually.of_forall fun N => ?_)
      simp only [mean, ContinuousMap.smul_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
  have hd : g ∈ closure (A : Set C(AddCircle (1:ℝ),ℂ)) := by
    change g ∈ A.topologicalClosure
    rw [show A.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨f,hf,hgf⟩ := Metric.mem_closure_iff.mp hd (ε/2) (half_pos he)
  rw [dist_eq_norm] at hgf
  filter_upwards [Metric.tendsto_nhds.mp (hp f hf) (ε/2) (half_pos he)] with N hN
  apply lt_of_le_of_lt (dist_triangle _ (mean N (fun n => v n * f (s n : AddCircle (1:ℝ)))) _)
  rw [dist_eq_norm]
  refine (add_lt_add_of_le_of_lt ?_ hN).trans_eq (add_halves _)
  have aux (n : ℕ) (_ : n < N) :
      ‖v n * g (s n : AddCircle (1:ℝ)) - v n * f (s n : AddCircle (1:ℝ))‖ ≤ ε/2 := by
    rw [← mul_sub,norm_mul,hv,one_mul,← ContinuousMap.sub_apply]
    exact ((g-f).norm_coe_le_norm _).trans hgf.le
  simpa only [mean,sum_sub_distrib,sub_div] using mean_estimate (half_pos he).le _ aux

theorem integer_wave (m : ℤ) : wave m = 1 := by
  unfold wave
  rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

theorem nat_wave (i : ℕ) : wave i = 1 := by exact_mod_cast integer_wave (i:ℤ)

/-- Periodization without a discontinuity at integer arguments. -/
theorem cutoff (t : ℝ) (i : ℕ) :
    ∃ g : C(AddCircle (1:ℝ),ℂ), ∀ r : ℝ,
      wave (t*r) * g (r : AddCircle (1:ℝ)) =
        wave (t*⌊r⌋) * wave (i*r) - wave (t*⌊r⌋) := by
  let f (x : ℝ) := wave (-t*x) * (wave (i*x) - 1)
  have h : f 0 = f 1 := by simp [f,nat_wave,show wave 0 = 1 by simp [wave]]
  have hc : Continuous f := by unfold f wave; fun_prop
  refine ⟨⟨_,AddCircle.liftIco_zero_continuous h hc.continuousOn⟩, fun r => ?_⟩
  change wave (t*r) * AddCircle.liftIco 1 0 f (r:AddCircle (1:ℝ)) = _
  rw [← AddCircle.coe_fract r, AddCircle.liftIco_zero_coe_apply
    (show Int.fract r ∈ Set.Ico 0 1 from ⟨Int.fract_nonneg r,Int.fract_lt_one r⟩)]
  have hi : wave (i * Int.fract r) = wave (i*r) := by
    calc
      _ = wave (((i:ℤ)*⌊r⌋ : ℤ) : ℝ) * wave (i * Int.fract r) := by rw [integer_wave,one_mul]
      _ = _ := by rw [← wave_add]; congr 1; push_cast; rw [← mul_add,Int.floor_add_fract]
  unfold f
  rw [hi,← mul_assoc,← wave_add]
  have ee : t*r + -t * Int.fract r = t * ⌊r⌋ := by
    rw [Int.fract]; ring
  rw [ee,mul_sub,mul_one]

/-- Real-to-integer phase transfer with arbitrary unit scalar weights.
    All integer shifts of one twisted average suffice. -/
theorem floor_transfer (s : ℕ → ℝ) (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ = 1)
    (t : ℝ)
    (hs : ∀ m : ℤ, m ≠ 0 → Tendsto (fun N => mean N (fun n => wave (m * s n))) atTop (𝓝 0))
    (ht : ∀ m : ℤ, Tendsto
      (fun N => mean N (fun n => u n * wave ((t+m) * s n))) atTop (𝓝 0)) :
    Tendsto (fun N => mean N (fun n => u n * wave (t * ⌊s n⌋))) atTop (𝓝 0) := by
  let x (n : ℕ) := u n * wave (t * ⌊s n⌋)
  have hx (n : ℕ) : ‖x n‖ = 1 := by simp [x,hu]
  refine orthogonal_means (L := id) (x := fun _ => x) tendsto_id
    (fun i _ n => x n * wave (i * s n)) (by intros; simp [hx]) ?_ ?_
  · intro i
    obtain ⟨g,hg⟩ := cutoff t i
    have hq := weighted_continuous s (fun n => u n * wave (t*s n)) (by intros; simp [hu])
      (fun m => by simpa only [add_mul,wave_add,mul_assoc] using ht m) g
    refine hq.congr' (Eventually.of_forall fun N => ?_)
    simp only [id, mean, ← sub_div, ← sum_sub_distrib, x]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [mul_assoc,hg,mul_sub,← mul_assoc]
  · intro i j hij
    refine (hs ((i:ℤ)-j) (by omega)).congr' (Eventually.of_forall fun N => ?_)
    simp only [id,mean]
    congr 1
    apply sum_congr rfl
    intro n _
    push_cast
    rw [sub_mul,wave_sub,map_mul,mul_mul_mul_comm (x n),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hx]
    simp

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaVector
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

variable {ι : Type*} [Fintype ι]

def RealCancellation (F : ι → ℕ → ℝ) : Prop :=
  ∀ t : ι → ℝ, t ≠ 0 → Tendsto
    (fun N => mean N (fun n => wave (∑ i, t i * F i n))) atTop (𝓝 0)

def Nonintegral (t : ι → ℝ) : Prop := ∃ i, wave (t i) ≠ 1

omit [Fintype ι] in
theorem Nonintegral.nonzero {t : ι → ℝ} (h : Nonintegral t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨i,hi⟩ := h
  exact hi (by simp [wave])

open scoped Classical

def replace (i : ι) (m : ℤ) (t : ι → ℝ) : ι → ℝ :=
  fun j => if j = i then t j + m else t j

omit [Fintype ι] in
theorem Nonintegral.replace {t : ι → ℝ} (h : Nonintegral t) (i : ι) (m : ℤ) :
    Nonintegral (Kuca.replace i m t) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  unfold Kuca.replace
  split
  · simpa only [wave_add,integer_wave,mul_one] using hj
  · exact hj

def mix (F : ι → ℕ → ℝ) (S : Finset ι) (t : ι → ℝ) (j : ι) (n : ℕ) : ℝ :=
  t j * (if j ∈ S then (⌊F j n⌋ : ℝ) else F j n)

theorem RealCancellation.mixed {F : ι → ℕ → ℝ} (h : RealCancellation F)
    (S : Finset ι) (t : ι → ℝ) (ht : Nonintegral t) :
    Tendsto (fun N => mean N (fun n => wave (∑ j, mix F S t j n))) atTop (𝓝 0) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simpa [mix] using h t ht.nonzero
  | @insert i S hi ih =>
    let v n := ∑ j ∈ univ.erase i, mix F S t j n
    have h1 (m : ℤ) (hm : m ≠ 0) :
        Tendsto (fun N => mean N (fun n => wave (m * F i n))) atTop (𝓝 0) := by
      let u : ι → ℝ := fun j => if i = j then m else 0
      have hu : u ≠ 0 := fun eq => hm (by simpa [u] using congrFun eq i)
      simpa [u,ite_mul] using h u hu
    have h2 (m : ℤ) : Tendsto
        (fun N => mean N (fun n => wave (v n) * wave ((t i + m) * F i n))) atTop (𝓝 0) := by
      refine (ih _ (ht.replace i m)).congr' (Eventually.of_forall fun N => ?_)
      change mean N _ = mean N _
      congr 1
      funext n
      rw [← wave_add]
      congr 1
      rw [← sum_erase_add _ _ (mem_univ i)]
      congr 1
      · apply sum_congr rfl
        intro j hj
        simp [mix,replace,(mem_erase.mp hj).1]
      · simp [mix,replace,hi]
    refine (floor_transfer (F i) (fun n => wave (v n)) (fun _ => wave_norm _) (t i) h1 h2).congr'
      (Eventually.of_forall fun N => ?_)
    congr 1
    funext n
    rw [← wave_add]
    congr 1
    rw [← sum_erase_add _ _ (mem_univ i)]
    congr 1
    · apply sum_congr rfl
      intro j hj
      simp [mix,(mem_erase.mp hj).1]
    · simp [mix]

/-- Simultaneous flooring in arbitrary finite dimension. -/
theorem RealCancellation.floor {F : ι → ℕ → ℝ} (h : RealCancellation F)
    (t : ι → ℝ) (ht : Nonintegral t) :
    Tendsto (fun N => mean N (fun n => wave (∑ i, t i * ⌊F i n⌋))) atTop (𝓝 0) := by
  simpa [mix] using h.mixed univ t ht

/-- Scalar model hypothesis after taking each real linear combination. -/
def Models (F : ι → ℕ → ℝ) : Prop :=
  ∀ t : ι → ℝ, t ≠ 0 → Nonempty (PolynomialModel fun n => ∑ i, t i * F i n)

theorem Models.real {F : ι → ℕ → ℝ} (h : Models F) : RealCancellation F :=
  fun t ht => (h t ht).some.cancellation

theorem Models.floor {F : ι → ℕ → ℝ} (h : Models F) (t : ι → ℝ) (ht : Nonintegral t) :
    Tendsto (fun N => mean N (fun n => wave (∑ i, t i * ⌊F i n⌋))) atTop (𝓝 0) :=
  h.real.floor t ht

end Dynamics.Kuca
end
end

-- Source module Dynamics.JKucaEmpirical
section
open Finset Filter Topology Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Dynamics.Kuca

open JointRotation MeasureTheory
open scoped Classical

variable {ι X : Type} [Fintype ι]

/-- Empirical law of the first N+1 rows. Repetitions contribute their
    full multiplicities, including at N = 0. -/
def empirical (a : ℕ → Times ι) (N : ℕ) (m : Times ι) : ℝ :=
  ∑ n ∈ range (N+1), if m = a n then ((N+1:ℕ):ℝ)⁻¹ else 0

theorem empirical_law (a : ℕ → Times ι) (N : ℕ) : Law (empirical a N) := by
  constructor
  · exact fun _ => sum_nonneg (fun _ _ => by split <;> positivity)
  · have h := hasSum_sum (s := range (N+1)) (fun n _ => hasSum_ite_eq (a n) ((N+1:ℕ):ℝ)⁻¹)
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)] at h
    exact h

theorem empirical_mean (a : ℕ → Times ι) (N : ℕ) (g : Times ι → ℂ) :
    (∑' m, (empirical a N m:ℂ) * g m) = mean (N+1) (fun n => g (a n)) := by
  let u (n : ℕ) (m : Times ι) :=
    (((if m = a n then ((N+1:ℕ):ℝ)⁻¹ else 0):ℝ):ℂ) * g m
  have h (n : ℕ) : HasSum (u n) (g (a n) / ((N+1:ℕ):ℂ)) := by
    have h' := hasSum_single (f:=u n) (a n) (by intros m hm; simp [u,hm])
    simpa [u,div_eq_mul_inv,mul_comm] using h'
  have he := (hasSum_sum (s:=range (N+1)) (fun n _ => h n)).tsum_eq
  simpa only [mean,empirical,Complex.ofReal_sum,sum_mul,u,div_eq_mul_inv] using he

theorem circle_wave (z : Circle) : ∃ r : ℝ, (z : ℂ) = wave r := by
  obtain ⟨x,h⟩ := (Complex.norm_eq_one_iff (z:ℂ)).mp (by simp)
  refine ⟨x / (2*Real.pi),?_⟩
  rw [← h,wave,← mul_assoc,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))]

theorem product_wave (t : ι → ℝ) (m : Times ι) :
    (∏ i, (wave (t i)) ^ m i) = wave (∑ i, t i * m i) := by
  unfold wave
  rw [Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

def times (F : ι → ℕ → ℝ) (n : ℕ) : Times ι := fun i => ⌊F i n⌋

theorem RealCancellation.cancels {F : ι → ℕ → ℝ} (h : RealCancellation F) :
    Cancels (empirical (times F)) := by
  intro θ hθ
  choose t ht using fun i => circle_wave (θ i)
  have h' : Nonintegral t := by
    by_contra hn
    apply hθ
    ext i
    rw [ht i]
    exact Classical.byContradiction (fun he => hn ⟨i,he⟩)
  refine ((h.floor _ h').comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun N => ?_)
  dsimp only [JointRotation.fourier,Function.comp_apply]
  rw [empirical_mean (times F) N (fun m => ∏ i, (θ i:ℂ) ^ m i)]
  simp only [ht,product_wave,times,Function.comp_apply]

theorem Models.cancels {F : ι → ℕ → ℝ} (h : Models F) :
    Cancels (empirical (times F)) := h.real.cancels

/-- The pure point application of the scalar part of Theorem E, a statement
    about the actual finite sums on the probability space. -/
theorem Models.pure_point {F : ι → ℕ → ℝ} (h : Models F)
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm X) (f : ι → X → ℂ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (hf : ∀ i, Approx μ (U i) (f i)) :
    Tendsto (fun N => ∫ x, ‖mean (N+1) (fun n => ∏ i, f i ((U i ^ ⌊F i n⌋) x)) -
      ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have q := JointRotation.pure_point (empirical_law (times F)) h.cancels he hi hf
  have hm (N : ℕ) (x : X) : average (empirical (times F) N) U f x =
      mean (N+1) (fun n => ∏ i, f i ((U i ^ ⌊F i n⌋) x)) :=
    empirical_mean (times F) N (fun m => ∏ i, f i ((U i ^ m i) x))
  simpa only [hm] using q

end Dynamics.Kuca
end
end

-- Source module Dynamics.JMain
section
/-! # Joint ergodicity, precise scope of the global result
This file combines the measured, arithmetic and analytic reductions.
Both remaining inputs are explicit parameters independent of the given
sampling law. The full commuting-system sufficiency statement is conditional. -/
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
open scoped Classical
structure Inputs (ι : Type) [Fintype ι] : Prop where
  lift : ∀ {J : Type} [Fintype J] (N : Names J)
    (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P),
    (∀ v, Lifts N.blocks (combine g v)) → PowerLift N g
  inverse : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    Reconstruct ν V

theorem global_criterion {ρ : ℕ → Times ι → ℝ} (hl : ∀ n, Law (ρ n)) (m : Inputs ι) :
    Global ρ ↔ Cancels ρ := by
  refine global_iff_of_boxes hl boxes ?_ ?_
  · intro J _ N g
    exact grid_tests N g (m.lift N g)
  · intro Y _ ν _ V he hi co
    exact ⟨pair_spectra ν V he hi co,m.inverse ν V he hi co⟩

theorem empirical_criterion (a : ℕ → Times ι) (m : Inputs ι) :
    Global (Kuca.empirical a) ↔ Cancels (Kuca.empirical a) :=
  global_criterion (Kuca.empirical_law a) m

theorem oscillatory_global {F : ι → ℕ → ℝ} (m : Inputs ι) (h : Kuca.Models F) :
    Global (Kuca.empirical (Kuca.times F)) :=
  (empirical_criterion _ m).mpr h.cancels
end Dynamics.JointRotation
end
end

-- Source module Dynamics.LiftBase
section
/-! Virtual splitting via minimization over normal compact residual kernels.
A successful lift need only be multiplicative modulo the residual subgroup. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting

variable {E Γ S I : Type} [Group E] [CommGroup Γ] [Group S] [Fintype I]

abbrev ad (K : Subgroup E) [K.Normal] (e : E) : MulAut K :=
  MulAut.conjNormal e

theorem ad_mul (K : Subgroup E) [K.Normal] (e d : E) (k : K) :
    ad K (e*d) k = ad K e (ad K d k) := by rw [ad,map_mul]; rfl

variable {K : Subgroup E} [K.Normal]

def shifts (q : K →* S) (e : E) : K →* S := q.comp (ad K e).toMonoidHom

def cut (q : K →* S) : Subgroup E where
  carrier := {a | ∃ x : K, x.val = a ∧ ∀ e, shifts q e x = 1}
  one_mem' := ⟨1,rfl,fun e => map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨x*y,rfl,fun e => by rw [map_mul,hx,hy,one_mul]⟩
  inv_mem' := by
    rintro _ ⟨x,rfl,hx⟩
    exact ⟨x⁻¹,rfl,fun e => by rw [map_inv,hx,inv_one]⟩

theorem cut_le (q : K →* S) : cut q ≤ K := by
  rintro _ ⟨x,rfl,_⟩
  exact x.property

theorem mem_cut (q : K →* S) (x : K) : x.val ∈ cut q ↔ ∀ e, shifts q e x = 1 := by
  constructor
  · rintro ⟨y,h,hy⟩
    rwa [← Subtype.ext h]
  · exact fun hx => ⟨x,rfl,hx⟩

instance normal_cut (q : K →* S) : (cut q).Normal where
  conj_mem := by
    rintro _ ⟨x,rfl,hx⟩ g
    refine ⟨ad K g x,rfl,fun e => ?_⟩
    change q (ad K e (ad K g x)) = 1
    rw [← ad_mul]
    exact hx _

theorem cut_killed (q : K →* S) {x : K} (h : x.val ∈ cut q) : q x = 1 := by
  have he := (mem_cut q x).mp h 1
  change q ((MulAut.conjNormal (1:E)) x) = 1 at he
  rwa [map_one,MulAut.one_apply] at he

def Good (π : E →* Γ) (H : Subgroup E) : Prop :=
  H ≤ π.ker ∧ ∃ D : ℕ, 0 < D ∧ ∃ f : Γ → E, (∀ x, π (f x) = x ^ D) ∧
    ∀ x y, f x * f y / f (x*y) ∈ H

theorem initial (π : E →* Γ) (sur : Function.Surjective π) : Good π π.ker := by
  choose f hf using sur
  exact ⟨le_rfl,1,Nat.one_pos,f,fun x => by rw [hf,pow_one],fun x y => by
    simp [MonoidHom.mem_ker,hf]⟩

theorem as_hom {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K) :
    ∃ t : Γ →* E ⧸ K, ∀ x, t x = QuotientGroup.mk' K (f x) := by
  refine ⟨MonoidHom.mk' (fun x => QuotientGroup.mk' K (f x)) (fun x y => ?_),fun _ => rfl⟩
  rw [← map_mul]
  exact (QuotientGroup.eq_iff_div_mem.mpr (hm x y)).symm

theorem comm_mod {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K) (x y : Γ) :
    f x * f y / (f y * f x) ∈ K := by
  obtain ⟨t,ht⟩ := as_hom hm
  apply QuotientGroup.eq_iff_div_mem.mp
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  rw [map_mul,map_mul,← ht,← ht,← map_mul,← map_mul,mul_comm]

theorem good_of_commuting (π : E →* Γ) (sub : K ≤ π.ker) (C : Chart I Γ)
    {D : ℕ} (pos : 0 < D) (g : I → E) (hg : ∀ i, π (g i) = (C.axis i) ^ D)
    (hc : ∀ i j, Commute (QuotientGroup.mk' K (g i)) (QuotientGroup.mk' K (g j))) :
    Good π K := by
  let P := QuotientGroup.lift K π sub
  obtain ⟨s,hs⟩ := section_of_generators P C _ hc D (fun i => hg i)
  choose f hf using fun x => QuotientGroup.mk'_surjective K (s x)
  refine ⟨sub,D,pos,f,fun x => ?_,fun x y => ?_⟩
  · change P (QuotientGroup.mk' K (f x)) = _
    rw [hf,hs]
  · apply QuotientGroup.eq_iff_div_mem.mp
    change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
    rw [map_mul,hf,hf,hf,map_mul]

theorem good_bot (π : E →* Γ) (h : Good π ⊥) :
    ∃ D : ℕ, 0 < D ∧ ∃ s : Γ →* E, ∀ x, π (s x) = x ^ D := by
  obtain ⟨_,D,pos,f,hf,hm⟩ := h
  exact ⟨D,pos, MonoidHom.mk' f (fun x y => (div_eq_one.mp (Subgroup.mem_bot.mp (hm x y))).symm), hf⟩

variable [TopologicalSpace E]

def Regular (E : Type) [Group E] [TopologicalSpace E] : Prop :=
  ∀ g : E, Continuous (fun x : E => g*x*g⁻¹)

theorem cont_ad (reg : Regular E) (e : E) : Continuous (ad K e) :=
  ((reg e).comp continuous_subtype_val).subtype_mk _

theorem compact_cut (reg : Regular E) (compact : IsCompact (K : Set E))
    (q : K →* S) (hq : ∀ s, IsClosed {x | q x = s}) : IsCompact (cut q : Set E) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have closed : IsClosed (⋂ e : E, {x : K | shifts q e x = 1}) :=
    isClosed_iInter (fun e => (hq 1).preimage (cont_ad reg e))
  convert closed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → E)) using 1
  ext a
  simp only [cut,Subgroup.coe_set_mk,Set.mem_setOf_eq,Set.mem_image,Set.mem_iInter,and_comm]

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.RotCompactBase
section
/-! # Orbit blocks and the group of simultaneous lifts
For each grid translation there is a lift on the label group. Keep all
lifts at first. The kernel acts by permutations on each individual block. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting.Rot
open Filter Topology
variable {Γ L J : Type} [CommGroup Γ] [AddCommGroup L]

variable (F : J → Γ → Set L)

def Spans : Prop :=
  ∀ H : AddSubgroup L, (∀ j a, F j a ⊆ H) → ∀ x, x ∈ H

def Realizes (a : Γ) (f : AddAut L) : Prop :=
  ∀ j b x, x ∈ F j b ↔ f x ∈ F j (a*b)

def bundle : Subgroup (Γ × AddAut L) where
  carrier := {p | Realizes F p.1 p.2}
  one_mem' := by
    intro j b x
    change x ∈ F j b ↔ x ∈ F j (1*b)
    rw [one_mul]
  mul_mem' := by
    rintro ⟨a,f⟩ ⟨d,g⟩ hf hg j b x
    change x ∈ F j b ↔ f (g x) ∈ F j ((a*d)*b)
    rw [mul_assoc]
    exact (hg j b x).trans (hf j _ _)
  inv_mem' := by
    rintro ⟨a,f⟩ hf j b x
    change x ∈ F j b ↔ f⁻¹ x ∈ F j (a⁻¹*b)
    have h : f⁻¹ x ∈ F j (a⁻¹*b) ↔ f (f⁻¹ x) ∈ F j (a*(a⁻¹*b)) := hf j _ _
    rw [mul_inv_cancel_left, AddAut.inv_apply_self] at h
    exact h.symm

def pr : bundle F →* Γ := (MonoidHom.fst _ _).comp (bundle F).subtype
def act : bundle F →* AddAut L := (MonoidHom.snd _ _).comp (bundle F).subtype

theorem pr_surj (lift : ∀ a, ∃ f, Realizes F a f) : Function.Surjective (pr F) := by
  intro a
  obtain ⟨f,hf⟩ := lift a
  exact ⟨⟨(a,f),hf⟩,rfl⟩

theorem move (e : bundle F) (j : J) (b : Γ) (x : L) :
    x ∈ F j b ↔ act F e x ∈ F j (pr F e * b) := e.property j b x

theorem preserves (e : (pr F).ker) (j : J) (b : Γ) (x : L) :
    x ∈ F j b ↔ act F e.val x ∈ F j b := by
  simpa only [MonoidHom.mem_ker.mp e.property,one_mul] using move F e.val j b x

def restrict (j : J) : (pr F).ker →* Equiv.Perm (F j 1) :=
  MonoidHom.mk' (fun e : (pr F).ker =>
    Equiv.Perm.subtypePerm (act F e.val).toEquiv (p := fun x => x ∈ F j 1)
      (preserves F e j 1)) (by
    intro a b
    apply Equiv.ext
    intro x
    exact Subtype.ext rfl)

theorem restrict_apply (j : J) (e : (pr F).ker) (x : F j 1) :
    (restrict F j e x).val = act F e.val x.val := rfl

theorem separate (gen : Spans F) (sur : Function.Surjective (pr F))
    (x : (pr F).ker) (h : ∀ j e, restrict F j (ad (pr F).ker e x) = 1) : x = 1 := by
  have all (j : J) (b : Γ) (y : L) (hy : y ∈ F j b) : act F x.val y = y := by
    obtain ⟨e,he⟩ := sur b⁻¹
    have hmem : act F e y ∈ F j 1 := by
      simpa only [he,inv_mul_cancel] using (move F e j b y).mp hy
    have hz := congrArg (fun f : Equiv.Perm (F j 1) => (f ⟨_,hmem⟩).val) (h j e)
    change act F (e*x.val*e⁻¹) (act F e y) = act F e y at hz
    rw [map_mul,map_mul,map_inv,AddAut.mul_apply,AddAut.mul_apply] at hz
    apply (act F e).injective
    rwa [show (act F e)⁻¹ (act F e y) = y from (act F e).symm_apply_apply y] at hz
  let H : AddSubgroup L := {
    carrier := {y | act F x.val y = y}
    zero_mem' := map_zero _
    add_mem' := fun {y z} hy hz => (map_add _ y z).trans (congrArg₂ (·+·) hy hz)
    neg_mem' := fun {y} hy => (map_neg _ y).trans (congrArg Neg.neg hy) }
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext (MonoidHom.mem_ker.mp x.property)
  apply AddEquiv.ext
  intro y
  exact gen H (fun j b _ hy => all j b _ hy) y
end Dynamics.Joint.Lifting.Rot
end
end

-- Source module Dynamics.RotCompactTopology
section
/-! # Compactness of the kernel in the pointwise topology
A kernel ultrafilter determines an eventual value on every member of a
finite block and hence on the generated group. Apply this to both the
automorphisms and their inverses. The limits remain mutually inverse. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting.Rot
open Filter Topology
variable {Γ L J : Type} [CommGroup Γ] [AddCommGroup L]

variable (F : J → Γ → Set L)

omit [CommGroup Γ] in
theorem point_limit {E : Type} (f : E → AddAut L) (u : Ultrafilter E)
    (gen : Spans F) (fin : ∀ j a, (F j a).Finite)
    (h : ∀ᶠ e in (u : Filter E), ∀ j a x, x ∈ F j a → f e x ∈ F j a) :
    ∀ x, ∃ y, ∀ᶠ e in (u : Filter E), f e x = y := by
  let H : AddSubgroup L := {
    carrier := {x | ∃ y, ∀ᶠ e in (u : Filter E), f e x = y}
    zero_mem' := ⟨0,Eventually.of_forall (fun e => map_zero _)⟩
    add_mem' := by
      rintro x z ⟨v,hv⟩ ⟨w,hw⟩
      refine ⟨v+w,?_⟩
      filter_upwards [hv,hw] with e he he'
      rw [map_add,he,he']
    neg_mem' := by
      rintro x ⟨v,hv⟩
      refine ⟨-v,?_⟩
      filter_upwards [hv] with e he
      rw [map_neg,he] }
  refine gen H ?_
  intro j a x hx
  letI : Finite (F j a) := (fin j a).to_subtype
  have he : ∀ᶠ e in (u : Filter E), ∃ y : F j a, f e x = y.val :=
    h.mono (fun e he => ⟨⟨_,he j a x hx⟩,rfl⟩)
  obtain ⟨y,hy⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨y.val,hy⟩

variable [TopologicalSpace L]

def evaluate (e : bundle F) : L → L := act F e

def pointTopology : TopologicalSpace (bundle F) :=
  TopologicalSpace.induced (evaluate F) inferInstance

attribute [local instance] pointTopology

theorem continuous_point (x : L) : Continuous (fun e : bundle F => act F e x) :=
  (continuous_apply x).comp (show Continuous (evaluate F) from continuous_induced_dom)

theorem regular [DiscreteTopology L] : Regular (bundle F) := by
  intro g
  apply (IsInducing.induced (evaluate F)).continuous_iff.mpr
  refine continuous_pi fun x => ?_
  change Continuous (fun e => act F (g * e * g⁻¹) x)
  simp only [map_mul,AddAut.mul_apply]
  exact (continuous_of_discreteTopology (f := (act F g : L → L))).comp (continuous_point _ _)

theorem closed [DiscreteTopology L] (j : J) (t : Equiv.Perm (F j 1)) :
    IsClosed {e | restrict F j e = t} := by
  have he : {e | restrict F j e = t} =
      ⋂ x : F j 1, {e : (pr F).ker | act F e.val x.val = (t x).val} := by
    ext e
    rw [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · exact fun h x => congrArg (fun p : Equiv.Perm (F j 1) => (p x).val) h
    · exact fun h => Equiv.ext fun x => Subtype.ext (h x)
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq
    ((continuous_point F x.val).comp continuous_subtype_val) continuous_const

theorem compact (gen : Spans F) (fin : ∀ j a, (F j a).Finite) :
    IsCompact ((pr F).ker : Set (bundle F)) := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro u hu
  have h : ∀ᶠ e in (u : Filter (bundle F)), e ∈ (pr F).ker := hu
  choose f hf using point_limit F (act F) u gen fin
    (h.mono fun e he j a x => (preserves F ⟨e,he⟩ j a x).mp)
  choose g hg using point_limit F (fun e => act F e⁻¹) u gen fin
    (h.mono fun e he j a x => (preserves F ⟨e⁻¹,(pr F).ker.inv_mem he⟩ j a x).mp)
  let k : AddAut L := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      obtain ⟨e,he,hg'⟩ := ((hf x).and (hg (f x))).exists
      rw [← hg',← he, map_inv]
      exact (act F e).symm_apply_apply x
    right_inv := by
      intro x
      obtain ⟨e,he,hf'⟩ := ((hg x).and (hf (g x))).exists
      rw [← hf',← he, map_inv]
      exact (act F e).apply_symm_apply x
    map_add' := by
      intro x y
      obtain ⟨e,he,hx,hy⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
      rw [← he,← hx,← hy,map_add] }
  have hm : Realizes F 1 k := by
    intro j a x
    obtain ⟨e,he,hx⟩ := (h.and (hf x)).exists
    change x ∈ F j a ↔ f x ∈ F j (1*a)
    rw [one_mul,← hx]
    exact preserves F ⟨e,he⟩ j a x
  refine ⟨⟨(1,k),hm⟩,MonoidHom.mem_ker.mpr rfl,?_⟩
  rw [← tendsto_id']
  apply (IsInducing.induced (evaluate F)).tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun x => (EventuallyEq.tendsto (hf x))
end Dynamics.Joint.Lifting.Rot
end
end

-- Source module Dynamics.RotCompactCore
section
/-! # Restricting to the subgroup generated by all orbit blocks
The ambient label group may have elements invisible to the family.
Restrict first so the conjugates of the finite permutation actions
separate all elements of the kernel. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting.Rot
open Filter Topology
variable {Γ L J : Type} [CommGroup Γ] [AddCommGroup L]

variable (F : J → Γ → Set L)

def core : AddSubgroup L := AddSubgroup.closure {x | ∃ j a, x ∈ F j a}

def reduced (j : J) (a : Γ) : Set (core F) := (core F).subtype ⁻¹' F j a

omit [CommGroup Γ] in
theorem sub_core (j : J) (a : Γ) : F j a ⊆ core F := by
  intro x hx
  exact AddSubgroup.subset_closure ⟨j,a,hx⟩

omit [CommGroup Γ] in
theorem spans_reduced : Spans (reduced F) := by
  intro H h x
  have hs : core F ≤ H.map (core F).subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro y ⟨j,a,hy⟩
    exact ⟨⟨y,sub_core F j a hy⟩,h j a hy,rfl⟩
  obtain ⟨y,hy,he⟩ := hs x.property
  exact (show y = x from Subtype.ext he) ▸ hy

omit [CommGroup Γ] in
theorem finite_reduced (fin : ∀ j a, (F j a).Finite) (j : J) (a : Γ) :
    (reduced F j a).Finite :=
  (fin j a).preimage (AddSubgroup.subtype_injective _).injOn

theorem stable {a : Γ} {e : AddAut L} (h : Realizes F a e) (x : core F) : e x.val ∈ core F := by
  have hs : core F ≤ (core F).comap e.toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro y ⟨j,b,hy⟩
    exact sub_core F j (a*b) ((h j b y).mp hy)
  exact hs x.property

theorem lift_reduced (hl : ∀ a, ∃ e, Realizes F a e) (a : Γ) :
    ∃ f, Realizes (reduced F) a f := by
  obtain ⟨e,he⟩ := hl a
  have h' : Realizes F a⁻¹ e⁻¹ := (bundle F).inv_mem (show (a,e) ∈ bundle F from he)
  let f : AddAut (core F) := {
    toFun := fun x => ⟨_,stable F he x⟩
    invFun := fun x => ⟨_,stable F h' x⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val) }
  exact ⟨f,fun j b x => he j b x.val⟩
end Dynamics.Joint.Lifting.Rot
end
end

-- Source module Dynamics.RotCompactSections
section
/-! # A virtual section gives commuting linear lifts on the generated subgroup. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting.Rot
open Filter Topology
variable {Γ L J : Type} [CommGroup Γ] [AddCommGroup L]


def Sections (Γ : Type) [CommGroup Γ] : Prop :=
  ∀ {E : Type} [Group E] [TopologicalSpace E] {I : Type} [Fintype I]
    {T : I → Type} [∀ j, Group (T j)] [∀ j, Finite (T j)]
    (π : E →* Γ) (r : ∀ j, π.ker →* T j),
    Regular E → Function.Surjective π → IsCompact (π.ker : Set E) →
    (∀ j t, IsClosed {x | r j x = t}) →
    (∀ x : π.ker, (∀ j e, r j (ad π.ker e x) = 1) → x = 1) →
    ∃ D : ℕ, 0 < D ∧ ∃ s : Γ →* E, ∀ x, π (s x) = x ^ D

variable (F : J → Γ → Set L)

theorem split [Fintype J] (sections : Sections Γ) (fin : ∀ j a, (F j a).Finite)
    (gen : Spans F) (lift : ∀ a, ∃ e, Realizes F a e) :
    ∃ D : ℕ, 0 < D ∧ ∃ s : Γ →* bundle F, ∀ x, pr F (s x) = x ^ D := by
  letI : TopologicalSpace L := ⊥
  letI : DiscreteTopology L := ⟨rfl⟩
  letI : TopologicalSpace (bundle F) := pointTopology F
  letI : ∀ j, Finite (F j 1) := fun j => (fin j 1).to_subtype
  have sur := pr_surj F lift
  exact sections (T := fun j => Equiv.Perm (F j 1)) (pr F) (restrict F)
    (regular F) sur (compact F gen fin) (closed F) (separate F gen sur)

def representation (s : Γ →* bundle F) : Representation ℤ Γ L where
  toFun a := (act F (s a)).toIntLinearEquiv.toLinearMap
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' a b := by rw [map_mul,map_mul]; rfl

theorem moved {D : ℕ} {s : Γ →* bundle F} (hs : ∀ a, pr F (s a) = a^D)
    (j : J) (a b : Γ) : F j (a*b^D) = representation F s b '' F j a := by
  have h (x : L) : x ∈ F j a ↔ (act F (s b)) x ∈ F j (a*b^D) := by
    rw [mul_comm a,← hs]
    exact move F _ _ _ _
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := (act F (s b)).surjective y
    exact ⟨x,(h x).mpr hy,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x).mp hx

theorem linear_lifts [Fintype J] (sections : Sections Γ) (fin : ∀ j a, (F j a).Finite)
    (lift : ∀ a, ∃ e, Realizes F a e) :
    ∃ (H : AddSubgroup L) (D : ℕ), 0 < D ∧ ∃ A : Representation ℤ Γ H,
    (∀ j a, F j a ⊆ H) ∧ (∀ j a b, H.subtype ⁻¹' F j (a*b^D) = A b '' (H.subtype ⁻¹' F j a)) := by
  obtain ⟨D,hD,s,hs⟩ := split (reduced F) sections (finite_reduced F fin)
    (spans_reduced F) (lift_reduced F lift)
  exact ⟨core F,D,hD,representation (reduced F) s,sub_core F,moved (reduced F) hs⟩
end Dynamics.Joint.Lifting.Rot
end
end

-- Source module Dynamics.RotCompact
section
/-! # From compact virtual sections to the exact rounded-grid lifting statement -/
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip Dynamics.Joint.Lifting.Rot

variable {J : Type} [Fintype J] (N : Names J)
    (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P)

def orbitBlocks (j : J) (a : Grid N.coords) : Set N.L :=
  N.blocks (combine g a.toAdd +ᵥ N.init j)

theorem orbitBlocks_axis (j : J) (a : CG N j) :
    orbitBlocks N g j (axis N j a) = chosen N g j a := by
  change N.blocks (combine g (Pi.single j a.toAdd) +ᵥ N.init j) = _
  rw [combine_single]
  rfl

theorem realizes_blocks (lift : ∀ v, Lifts N.blocks (combine g v))
    (a : Grid N.coords) : ∃ e, Realizes (orbitBlocks N g) a e := by
  obtain ⟨e,he⟩ := lift a.toAdd
  refine ⟨e,?_⟩
  intro j b x
  unfold orbitBlocks
  rw [toAdd_mul,map_add,add_vadd,← he]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,heq⟩
    exact (e.injective heq) ▸ hy

theorem powerLift_of_sections (sections : Sections (Grid N.coords))
    (lift : ∀ v, Lifts N.blocks (combine g v)) : PowerLift N g := by
  obtain ⟨H,D,hD,A,sub,eq⟩ := linear_lifts (orbitBlocks N g) sections
    (fun j a => N.finite _) (realizes_blocks N g lift)
  refine ⟨H,D,hD,A,?_,?_⟩
  · intro j v
    rw [← orbitBlocks_axis]
    exact sub _ _
  · intro j u v
    rw [← orbitBlocks_axis,← orbitBlocks_axis,map_mul,map_pow]
    exact eq j _ _

end Dynamics.JointRotation
end
end

-- Source module Dynamics.LiftSeeds
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {E Γ S T I : Type} [Group E] [CommGroup Γ] [Group S] [Group T]
  {K : Subgroup E} [K.Normal]

def Seeded (q : K →* S) (f : Γ → E) : Prop :=
  ∃ t : Finset E, ∀ e : E, ∃ a ∈ t, ∃ x : Γ, shifts q e = shifts q (a * f x)

theorem seeded [Group.FG Γ] (π : E →* Γ) (sur : Function.Surjective π)
    {D : ℕ} (hp : 0 < D) {f : Γ → E} (hf : ∀ x, π (f x) = x ^ D)
    {q : K →* S} (fin : (Set.range fun b : π.ker => shifts q b.val).Finite) :
    Seeded q f := by
  let P := powMonoidHom (α := Γ) D
  letI : P.range.FiniteIndex := powers_finite_index Γ hp
  obtain ⟨r,hr⟩ := coset_reps P
  choose u hu using fun i => sur (r i)
  choose z hz using fun a : Set.range (fun b : π.ker => shifts q b.val) => a.property
  letI := fin.fintype
  let t := Set.range fun p : (Set.range fun b : π.ker => shifts q b.val) × (Γ ⧸ P.range) =>
    (z p.1).val * u p.2
  have ht : t.Finite := Set.finite_range _
  refine ⟨ht.toFinset, fun e => ?_⟩
  obtain ⟨i,x,h⟩ := hr (π e)
  let b : π.ker := ⟨e / (u i * f x),by
    rw [MonoidHom.mem_ker,map_div,map_mul,hu,hf,div_eq_one]
    exact h.symm⟩
  let s : Set.range (fun b : π.ker => shifts q b.val) := ⟨_,b,rfl⟩
  refine ⟨(z s).val * u i,ht.mem_toFinset.mpr ⟨(s,i),rfl⟩,x,?_⟩
  have hb : e = b.val * (u i * f x) := (div_mul_cancel _ _).symm
  have hz' : shifts q b.val = shifts q (z s).val := (hz s).symm
  rw [hb,mul_assoc]
  ext a
  change q (ad K _ a) = q (ad K _ a)
  rw [ad_mul,ad_mul K (z s).val]
  exact DFunLike.congr_fun hz' _

theorem finite_shifts [Finite T] (π : E →* Γ) (sub : K ≤ π.ker)
    (r : π.ker →* T) (q : K →* S)
    (fac : ∀ x y : K, r (Subgroup.inclusion sub x) = r (Subgroup.inclusion sub y) → q x = q y) :
    (Set.range fun b : π.ker => shifts q b.val).Finite := by
  choose u hu using r.rangeRestrict_surjective
  apply (Set.finite_range fun t : r.range => shifts q (u t).val).subset
  rintro _ ⟨b,rfl⟩
  refine ⟨r.rangeRestrict b,?_⟩
  have he : r (u (r.rangeRestrict b)) = r b := congrArg Subtype.val (hu _)
  have e (z : π.ker) (a : K) : Subgroup.inclusion sub (ad K z.val a) =
      z * Subgroup.inclusion sub a * z⁻¹ := rfl
  ext a
  apply fac
  simp only [MulEquiv.coe_toMonoidHom]
  rw [e,e,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,he]

theorem simple_image (T : Type) [Group T] [Finite T] [Nontrivial T] :
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S)
        (q : T →* S), Function.Surjective q := by
  let P (n : ℕ) := ∃ (B : Type) (_ : Group B) (_ : Finite B) (_ : Nontrivial B)
    (q : T →* B), Function.Surjective q ∧ Nat.card B = n
  have h : ∃ n, P n := ⟨_,T,inferInstance,inferInstance,inferInstance,
      MonoidHom.id _, Function.surjective_id,rfl⟩
  obtain ⟨B,gr,fi,nt,q,sur,hq⟩ := Nat.find_spec h
  refine ⟨B,gr,fi,⟨fun N hN => ?_⟩,q,sur⟩
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  by_contra ht
  haveI : Nontrivial (B ⧸ N) := by
    by_contra he
    haveI := not_nontrivial_iff_subsingleton.mp he
    apply ht
    exact top_unique (fun a _ => (QuotientGroup.eq_one_iff (N := N) a).mp
      (Subsingleton.elim _ _))
  have lower := Nat.find_min' h (show P (Nat.card (B ⧸ N)) from
    ⟨B ⧸ N,inferInstance,inferInstance,inferInstance,(QuotientGroup.mk' N).comp q,
      (QuotientGroup.mk'_surjective N).comp sur,rfl⟩)
  rw [← hq] at lower
  have hn : ¬ Function.Injective (QuotientGroup.mk' N) := by
    intro inj
    apply hb
    exact bot_unique fun a ha => Subgroup.mem_bot.mpr (inj (by
      rw [map_one]; exact (QuotientGroup.eq_one_iff a).mpr ha))
  letI := Fintype.ofFinite B
  letI := Fintype.ofFinite (B ⧸ N)
  simp only [Nat.card_eq_fintype_card] at lower
  exact not_lt_of_ge lower (Fintype.card_lt_of_surjective_not_injective _
    (QuotientGroup.mk'_surjective N) hn)

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftMinimum
section
/-! A single simple layer suffices. Minimize the sum of the orders of the
kernel images at a finite collection of orbit representatives. Cutting by
one simple quotient of one image and all its translates strictly lowers
the sum. This avoids a simultaneous decomposition into mixed simple types. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting

variable {E Γ S I J : Type} [Group E] [TopologicalSpace E] [CommGroup Γ]
    [Group.FG Γ] [Group S] [Fintype I] [Fintype J]

def Corrects {K : Subgroup E} [K.Normal] (q : K →* S) (f : Γ → E) (C : Chart I Γ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ v : I → K, ∀ i j,
    Commute (QuotientGroup.mk' (cut q) ((v i).val * f (C.axis i) ^ d))
      (QuotientGroup.mk' (cut q) ((v j).val * f (C.axis j) ^ d))

def SimpleLayers (C : Chart I Γ) (E : Type) [Group E] [TopologicalSpace E] : Prop :=
  ∀ {K : Subgroup E} [K.Normal], IsCompact (K : Set E) →
    ∀ {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (q : K →* S),
    Function.Surjective q → (∀ s, IsClosed {x | q x = s}) →
    ∀ (f : Γ → E), (∀ x y, f x * f y / f (x*y) ∈ K) →
    Seeded q f → Corrects q f C

variable (π : E →* Γ) (C : Chart I Γ)
    {T : J → Type} [∀ j, Group (T j)] [∀ j, Finite (T j)] (r : ∀ j, π.ker →* T j)

def pointImage (H : Subgroup E) (j : J) : Set (T j) :=
  {t | ∃ x : π.ker, x.val ∈ H ∧ r j x = t}

omit [TopologicalSpace E] [Group.FG Γ] [Fintype J] [∀ (j : J), Finite (T j)] in
theorem point_mono {H K : Subgroup E} (hle : H ≤ K) (j : J) :
    pointImage π r H j ⊆ pointImage π r K j := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hle hx,rfl⟩

omit [Fintype J] in
theorem refine_image (reg : Regular E) (sur : Function.Surjective π)
    (rc : ∀ j t, IsClosed {x | r j x = t}) (layer : SimpleLayers C E)
    {K : Subgroup E} [K.Normal] (hK : Good π K) (compact : IsCompact (K : Set E))
    (j : J) (y : π.ker) (hy : y.val ∈ K) (ne : r j y ≠ 1) :
    ∃ H : Subgroup E, H.Normal ∧ Good π H ∧ IsCompact (H : Set E) ∧ H ≤ K ∧
      pointImage π r H j ⊂ pointImage π r K j := by
  obtain ⟨sub,D,pos,f,hf,hm⟩ := hK
  let a := (r j).comp (Subgroup.inclusion sub)
  haveI : Nontrivial a.range :=
    ⟨⟨a.rangeRestrict ⟨y.val,hy⟩,1,fun h => ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨B,gr,fi,si,b,hb⟩ := simple_image a.range
  let q := b.comp a.rangeRestrict
  have hq : Function.Surjective q := hb.comp a.rangeRestrict_surjective
  have cq (t : B) : IsClosed {x | q x = t} := by
    have h : {x | q x = t} = ⋃ u : {u : a.range // b u = t}, {x : K | a x = u.val.val} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      constructor
      · exact fun hx => ⟨⟨a.rangeRestrict x,hx⟩,rfl⟩
      · rintro ⟨u,hu⟩
        change b (a.rangeRestrict x) = _
        rw [show a.rangeRestrict x = u.val from Subtype.ext hu,u.property]
    rw [h]
    have cont : Continuous (Subgroup.inclusion sub) := continuous_subtype_val.subtype_mk _
    exact isClosed_iUnion_of_finite fun u => (rc j _).preimage cont
  have hs : Seeded q f := seeded π sur pos hf
    (finite_shifts π sub (r j) q fun x y e => congrArg b (Subtype.ext e))
  obtain ⟨d,hd,v,hv⟩ := layer compact q hq cq f hm hs
  have good : Good π (cut q) := by
    apply good_of_commuting π ((cut_le q).trans sub) C (Nat.mul_pos pos hd) _ _ hv
    intro i
    rw [map_mul,MonoidHom.mem_ker.mp (sub (v i).property),one_mul,map_pow,hf,pow_mul]
  refine ⟨cut q,inferInstance,good,compact_cut reg compact q cq,cut_le q,
    point_mono π r (cut_le q) j,?_⟩
  intro incl
  obtain ⟨z,hz⟩ := exists_ne (1:B)
  obtain ⟨x,rfl⟩ := hq z
  obtain ⟨u,hu,he⟩ := incl (show a x ∈ pointImage π r K j from
    ⟨Subgroup.inclusion sub x,x.property,rfl⟩)
  let w : K := ⟨u.val,cut_le q hu⟩
  have ew : a.rangeRestrict w = a.rangeRestrict x := Subtype.ext he
  exact hz ((congrArg b ew).symm.trans (cut_killed q (x:=w) hu))

theorem section_of_layers (reg : Regular E) (sur : Function.Surjective π)
    (compact : IsCompact (π.ker : Set E)) (rc : ∀ j t, IsClosed {x | r j x = t})
    (sep : ∀ x : π.ker, (∀ j e, r j (ad π.ker e x) = 1) → x = 1)
    (layer : SimpleLayers C E) :
    ∃ D : ℕ, 0 < D ∧ ∃ s : Γ →* E, ∀ x, π (s x) = x ^ D := by
  let wt (K : Subgroup E) := ∑ j, (pointImage π r K j).ncard
  let P (n : ℕ) := ∃ K : Subgroup E, K.Normal ∧ Good π K ∧ IsCompact (K : Set E) ∧ wt K = n
  have h : ∃ n, P n := ⟨_,π.ker,inferInstance,initial π sur,compact,rfl⟩
  obtain ⟨K,hN,hK,cp,hw⟩ := Nat.find_spec h
  apply good_bot
  suffices K = ⊥ by rwa [← this]
  apply bot_unique
  intro x hx
  let y : π.ker := ⟨x,hK.1 hx⟩
  suffices y = 1 from Subgroup.mem_bot.mpr (congrArg Subtype.val this)
  apply sep
  intro j e
  by_contra ne
  obtain ⟨H,h₁,h₂,h₃,h₄,h₅⟩ := refine_image π C r reg sur rc layer hK cp j
    (ad π.ker e y) (hN.conj_mem x hx e) ne
  have lower := Nat.find_min' h (show P (wt H) from ⟨H,h₁,h₂,h₃,rfl⟩)
  rw [← hw] at lower
  exact not_lt_of_ge lower (Finset.sum_lt_sum
    (fun i _ => Set.ncard_le_ncard (point_mono π r h₄ i))
    ⟨j,Finset.mem_univ j, Set.ncard_lt_ncard h₅⟩)

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftDual
section
/-! Compact subgroups of elementary abelian products give the full dual
of their coordinate span. Surjectivity reduces to finite-dimensional
duality and the finite-intersection property. -/

open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {p : ℕ} [Fact p.Prime] {K V : Type} [Group K] [AddCommGroup V] [Module (ZMod p) V]

theorem eval_onto_finite [Module.Finite (ZMod p) V]
    (ev : K → Dual (ZMod p) V)
    (mul : ∀ x y, ev (x*y) = ev x + ev y)
    (faith : ∀ z : V, (∀ x, ev x z = 0) → z = 0) :
    Function.Surjective ev := by
  let a : Additive K →+ Dual (ZMod p) V := AddMonoidHom.mk' (fun x => ev x.toMul)
    (fun x y => mul x.toMul y.toMul)
  let W := AddSubgroup.toZModSubmodule p a.range
  have top : W = ⊤ := by
    by_contra h
    obtain ⟨f,hf,le⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    obtain ⟨z,rfl⟩ := (Module.evalEquiv (ZMod p) V).surjective f
    have hz : z = 0 := by
      apply faith
      intro x
      exact LinearMap.mem_ker.mp (le (show ev x ∈ W from ⟨Additive.ofMul x,rfl⟩))
    exact hf (by rw [hz,map_zero])
  intro f
  obtain ⟨x,hx⟩ := (show f ∈ W by rw [top]; exact Submodule.mem_top)
  exact ⟨x.toMul,hx⟩

theorem eval_onto [TopologicalSpace K] [CompactSpace K] (ev : K → Dual (ZMod p) V)
    (mul : ∀ x y, ev (x*y) = ev x + ev y)
    (faith : ∀ z : V, (∀ x, ev x z = 0) → z = 0)
    (cl : ∀ z t, IsClosed {x | ev x z = t}) :
    Function.Surjective ev := by
  intro f
  let t (z : V) := {x : K | ev x z = f z}
  have good (u : Finset V) : (Set.univ ∩ ⋂ z ∈ u, t z).Nonempty := by
    let L := Submodule.span (ZMod p) (u : Set V)
    letI : Module.Finite (ZMod p) L := Module.Finite.iff_fg.mpr
      (Submodule.fg_span u.finite_toSet)
    have a : Function.Surjective (fun x => (ev x).comp L.subtype) := by
      apply eval_onto_finite
      · intro x y
        rw [mul,LinearMap.add_comp]
      · intro z hz
        exact Subtype.ext (faith _ hz)
    obtain ⟨x,hx⟩ := a (f.comp L.subtype)
    refine ⟨x,Set.mem_univ _,Set.mem_iInter.mpr fun z => Set.mem_iInter.mpr fun hz => ?_⟩
    exact DFunLike.congr_fun hx ⟨z,Submodule.subset_span hz⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty t (fun z => cl _ _) good
  exact ⟨x,LinearMap.ext fun z => Set.mem_iInter.mp hx z⟩

variable {E Γ : Type} [Group E] [CommGroup Γ] {H : Subgroup E} [H.Normal]

abbrev Ch (p : ℕ) (H : Subgroup E) := Additive H →+ ZMod p

def pull (p : ℕ) (H : Subgroup E) [H.Normal] (e : E) :
    Ch p H →ₗ[ZMod p] Ch p H where
  toFun a := a.comp (ad H e).toAdditive.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_eval (p : ℕ) (e : E) (a : Ch p H) (k : H) :
    pull p H e a (Additive.ofMul k) = a (Additive.ofMul (ad H e k)) := rfl

theorem pull_eq (p : ℕ) (a b : E) (h : a / b ∈ H) :
    pull p H a = pull p H b := by
  let z : H := ⟨a / b,h⟩
  have he (k : H) : ad H a k = z * ad H b k * z⁻¹ := by
    apply Subtype.ext
    simp [z,ad,div_eq_mul_inv,mul_assoc]
  apply LinearMap.ext
  intro v
  apply AddMonoidHom.ext
  intro k
  change v (Additive.ofMul (ad H a k.toMul)) = v (Additive.ofMul (ad H b k.toMul))
  rw [he]
  simp

def pullRep (p : ℕ) {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ H) :
    Representation (ZMod p) Γ (Ch p H) where
  toFun x := pull p H (f x)
  map_one' := by
    have h : f 1 / (1:E) ∈ H := by simpa using hm 1 1
    rw [pull_eq p _ _ h]
    ext v k
    change v (Additive.ofMul (ad H 1 k.toMul)) = v k
    rw [ad,map_one,MulAut.one_apply]
    rfl
  map_mul' x y := by
    rw [mul_comm x y,← pull_eq p _ _ (hm y x)]
    ext v k
    change v (Additive.ofMul (ad H (f y * f x) k.toMul)) = v (Additive.ofMul (ad H (f y) (ad H (f x) k.toMul)))
    rw [ad_mul]

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftSpan
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting

variable {E Γ S : Type} [Group E] [CommGroup Γ] [Group S] {p : ℕ} [Fact p.Prime]
    {K : Subgroup E} [K.Normal] (q : K →* S) (e : S ≃* Multiplicative (ZMod p))

def obs (a : E) : Ch p K :=
  AddMonoidHom.mk' (fun x => (e (shifts q a x.toMul)).toAdd)
    (fun x y => by simp only [toMul_add,map_mul,toAdd_mul])

def Obs := Submodule.span (ZMod p) (Set.range (obs q e))

def coord (a : E) : Obs q e := ⟨obs q e a,Submodule.subset_span ⟨a,rfl⟩⟩

theorem pull_obs (a b : E) : pull p K b (obs q e a) = obs q e (a*b) := by
  ext x
  change (e (q (ad K a (ad K b x.toMul)))).toAdd = (e (q (ad K (a*b) x.toMul))).toAdd
  rw [ad_mul]

theorem stable (b : E) (z : Ch p K) (hz : z ∈ Obs q e) : pull p K b z ∈ Obs q e := by
  refine Submodule.span_induction (p := fun x _ => pull p K b x ∈ Obs q e)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a,rfl⟩
    rw [pull_obs]
    exact (coord q e _).property
  · change pull p K b 0 ∈ Obs q e; rw [map_zero]; exact (Obs q e).zero_mem
  · intro _ _ _ _ h k; rw [map_add]; exact (Obs q e).add_mem h k
  · intro t _ _ h; rw [map_smul]; exact (Obs q e).smul_mem t h

variable {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K)

def repObs (hm : ∀ x y, f x * f y / f (x*y) ∈ K) : Representation (ZMod p) Γ (Obs q e) where
  toFun x := (pullRep p hm x).restrict (stable q e (f x))
  map_one' := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (DFunLike.congr_fun (map_one (pullRep p hm)) z.val)
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (DFunLike.congr_fun (map_mul (pullRep p hm) x y) z.val)

def value (k : K) : Dual (ZMod p) (Obs q e) where
  toFun z := z.val (Additive.ofMul k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem value_mul (a b : K) : value q e (a*b) = value q e a + value q e b :=
  LinearMap.ext fun z => map_add z.val (Additive.ofMul a) (Additive.ofMul b)

theorem value_zero (a : K) : value q e a = 0 ↔ a.val ∈ cut q := by
  rw [mem_cut]
  constructor
  · intro h g
    have h' : (e (shifts q g a)).toAdd = 0 := DFunLike.congr_fun h (coord q e g)
    exact e.injective ((Multiplicative.toAdd.injective h').trans (map_one e).symm)
  · intro h
    apply LinearMap.ext
    intro z
    change z.val (Additive.ofMul a) = 0
    refine Submodule.span_induction (p := fun x _ => x (Additive.ofMul a) = 0)
      ?_ ?_ ?_ ?_ z.property
    · rintro _ ⟨b,rfl⟩
      change (e (shifts q b a)).toAdd = 0
      rw [h,map_one]; rfl
    · rfl
    · intro _ _ _ _ h₁ h₂; simp [h₁,h₂]
    · intro _ _ _ h₁; simp [h₁]

theorem obs_finite
    [Module (MonoidAlgebra (ZMod p) Γ) (Obs q e)]
    [IsScalarTower (ZMod p) (MonoidAlgebra (ZMod p) Γ) (Obs q e)]
    (act : ∀ x z, (MonoidAlgebra.of (ZMod p) Γ x) • z = repObs q e hm x z)
    (seeds : Seeded q f) :
    Module.Finite (MonoidAlgebra (ZMod p) Γ) (Obs q e) := by
  obtain ⟨t,ht⟩ := seeds
  let R := MonoidAlgebra (ZMod p) Γ
  let s := coord q e '' (t : Set E)
  let W := Submodule.span R s
  have mem (a : E) : coord q e a ∈ W := by
    obtain ⟨b,hb,x,h⟩ := ht a
    have h' : (MonoidAlgebra.of (ZMod p) Γ x) • coord q e b = coord q e a := by
      rw [act]
      apply Subtype.ext
      change pull p K (f x) (obs q e b) = obs q e a
      rw [pull_obs]
      ext z
      change (e (shifts q _ z.toMul)).toAdd = (e (shifts q _ z.toMul)).toAdd
      rw [h]
    rw [← h']
    exact W.smul_mem _ (Submodule.subset_span ⟨b,hb,rfl⟩)
  have top : W = ⊤ := by
    apply top_unique
    rintro ⟨z,hz⟩ _
    refine Submodule.span_induction (p := fun x h => (⟨x,h⟩ : Obs q e) ∈ W)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨b,rfl⟩; exact mem b
    · exact W.zero_mem
    · intro _ _ _ _ h k; exact W.add_mem h k
    · intro a _ _ h; exact (W.restrictScalars (ZMod p)).smul_mem a h
  exact ⟨by rw [← top]; exact Submodule.fg_span (t.finite_toSet.image _)⟩

theorem value_surj [Finite S] [TopologicalSpace E] (reg : Regular E)
    (compact : IsCompact (K : Set E)) (cl : ∀ s, IsClosed {x | q x = s}) :
    Function.Surjective (value q e) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : TopologicalSpace (ZMod p) := ⊥
  letI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  letI : ContinuousAdd (ZMod p) := ⟨continuous_of_discreteTopology⟩
  apply eval_onto _ (value_mul q e)
  · intro z h
    exact Subtype.ext (AddMonoidHom.ext fun x => h x.toMul)
  intro z t
  have cont : Continuous (fun k : K => z.val (Additive.ofMul k)) := by
    refine Submodule.span_induction (p := fun x _ => Continuous (fun k : K => x (Additive.ofMul k)))
      ?_ ?_ ?_ ?_ z.property
    · rintro _ ⟨a,rfl⟩
      letI : TopologicalSpace S := ⊥
      letI : DiscreteTopology S := ⟨rfl⟩
      have cq : Continuous q := by
        rw [continuous_iff_isClosed]
        intro u _
        rw [show q ⁻¹' u = ⋃ s : u, {x | q x = s.val} by ext x; simp]
        exact isClosed_iUnion_of_finite (fun s => cl _)
      exact (continuous_of_discreteTopology : Continuous (fun u : S => (e u).toAdd)).comp
        (cq.comp (cont_ad reg a))
    · exact continuous_const
    · intro _ _ _ _ h k; exact h.add k
    · intro a _ _ h
      exact (continuous_of_discreteTopology : Continuous (fun x : ZMod p => a • x)).comp h
  exact (isClosed_singleton (x := t)).preimage cont

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftEval
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting

variable {E Γ S I R V : Type} [Group E] [CommGroup Γ] [Group S] [Fintype I]
    {K : Subgroup E} [K.Normal] (q : K →* S)
    {F : Type} [Field F] [AddCommGroup V] [Module F V]
    [CommRing R] [IsDomain R] [Algebra F R] [Module R V] [IsScalarTower F R V]
    [IsNoetherianRing R] [Module.Finite R V] (p : ℕ) [Fact p.Prime] [CharP R p]

include p in
theorem corrects_of_eval (f : Γ → E) (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
    (C : Chart I Γ) (ev : K → Dual F V)
    (mul : ∀ a b, ev (a*b) = ev a + ev b)
    (ker : ∀ k : K, ev k = 0 ↔ k.val ∈ cut q)
    (sur : Function.Surjective ev)
    (t : Γ → R) (act : ∀ x k, ev (ad K (f x) k) = trans (t x) (ev k)) :
    Corrects q f C := by
  let P := QuotientGroup.mk' (cut q)
  choose u hu using sur
  have eq (a b : K) : ev a = ev b ↔ P a.val = P b.val := by
    have e : ev (a/b) + ev b = ev a := by rw [← mul,div_mul_cancel]
    rw [← e,add_eq_right,ker]
    exact QuotientGroup.eq_iff_div_mem.symm
  let w : KernelMap F V (E ⧸ cut q) :=
    { incl := fun a => P (u a).val
      mul := fun a b => by
        rw [← map_mul]
        exact (eq _ (u a * u b)).mp (by rw [hu,mul,hu,hu])
      inj := fun a b h => by simpa only [hu] using (eq (u a) (u b)).mpr h }
  let x (i : I) := t (C.axis i) - 1
  let g (i : I) := P (f (C.axis i))
  have ag (i : I) : Acts w (g i) (x i + 1) := by
    intro a
    rw [show x i + 1 = t (C.axis i) by simp [x]]
    have he : P (ad K (f (C.axis i)) (u a)).val = w.incl (trans (t (C.axis i)) a) :=
      (eq _ _).mp (by rw [act,hu,hu])
    rw [← he,ad,MulAut.conjNormal_apply,map_mul,map_mul,map_inv]
    exact (inv_mul_cancel_right _ _).symm
  let d (i j : I) : K := ⟨_,comm_mod hm (C.axis i) (C.axis j)⟩
  have swap (i j : I) : g i * g j = w.incl (ev (d i j)) * (g j * g i) := by
    have hd : w.incl (ev (d i j)) = P (d i j).val := (eq _ _).mp (hu _)
    rw [hd]
    simp [d,g,map_div]
  obtain ⟨r,_,v,hv⟩ := commuting_powers p w x g (fun i j => ev (d i j)) ag swap
  refine ⟨p ^ r,pow_pos (Nat.Prime.pos Fact.out) _,fun i => u (v i),fun i j => ?_⟩
  rw [map_mul,map_pow,map_mul,map_pow]
  exact hv i j

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftAbelian
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting

variable {E Γ S I : Type} [Group E] [TopologicalSpace E] [CommGroup Γ]
    [Group.FG Γ] [UniqueProds Γ] [CommGroup S] [Finite S] [IsSimpleGroup S] [Fintype I]
    {K : Subgroup E} [K.Normal]

set_option maxHeartbeats 1200000 in
theorem abelian_layer (reg : Regular E) (compact : IsCompact (K : Set E))
    (C : Chart I Γ) (q : K →* S) (cl : ∀ s, IsClosed {x | q x = s})
    (f : Γ → E) (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
    (seeds : Seeded q f) : Corrects q f C := by
  let p := Nat.card S
  letI : Fact p.Prime := ⟨IsSimpleGroup.prime_card (α := S)⟩
  let e : S ≃* Multiplicative (ZMod p) := (zmodCyclicMulEquiv IsSimpleGroup.isCyclic).symm
  let R := MonoidAlgebra (ZMod p) Γ
  letI : Algebra.FiniteType (ZMod p) R := MonoidAlgebra.finiteType_iff_group_fg.mpr inferInstance
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing (ZMod p) R
  letI : CharP R p := (Algebra.charP_iff (ZMod p) R p).mp inferInstance
  let A := repObs q e hm
  letI : Module R (Obs q e) := Module.compHom _ A.asAlgebraHom.toRingHom
  letI : IsScalarTower (ZMod p) R (Obs q e) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a z
    change A.asAlgebraHom (algebraMap (ZMod p) R a) z = _
    rw [AlgHom.commutes]
    rfl
  let t : Γ → R := MonoidAlgebra.of (ZMod p) Γ
  have act (x : Γ) (z : Obs q e) : t x • z = A x z := by
    change A.asAlgebraHom (MonoidAlgebra.of _ _ x) z = _
    rw [Representation.asAlgebraHom_of]
  letI : Module.Finite R (Obs q e) := obs_finite q e hm act seeds
  apply corrects_of_eval q p f hm C (value q e) (value_mul q e) (value_zero q e)
    (value_surj q e reg compact cl) t
  intro x k
  apply LinearMap.ext
  intro z
  rw [trans_apply,act]
  rfl

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftProduct
section
/-! Simultaneous interpolation on distinct simple nonabelian coordinates. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {K S J : Type} [Group K] [Group S] [Finite S]

theorem same_ker_auto (a b : K →* S) (sa : Function.Surjective a)
    (sb : Function.Surjective b) (le : a.ker ≤ b.ker) :
    ∃ u : MulAut S, ∀ k, b k = u (a k) := by
  choose t ht using sa
  let f := a.liftOfRightInverse t ht (⟨b,le⟩ : {g : K →* S // a.ker ≤ g.ker})
  have he (k : K) : f (a k) = b k := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have sur : Function.Surjective f := by
    intro s
    obtain ⟨k,rfl⟩ := sb s
    exact ⟨_,he k⟩
  exact ⟨MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,
    fun k => (he k).symm⟩

theorem same_ker_of_le (a b : K →* S) (sa : Function.Surjective a)
    (sb : Function.Surjective b) (le : a.ker ≤ b.ker) : a.ker = b.ker := by
  obtain ⟨u,hu⟩ := same_ker_auto a b sa sb le
  ext x
  simp [MonoidHom.mem_ker,hu]

variable [IsSimpleGroup S]

omit [Finite S] in
theorem onto_if_visible (a : K →* S) (sa : Function.Surjective a)
    (H : Subgroup K) [H.Normal] (z : K) (hz : z ∈ H) (ne : a z ≠ 1) (s : S) :
    ∃ x ∈ H, a x = s := by
  rcases (Subgroup.Normal.map (inferInstance : H.Normal) a sa).eq_bot_or_eq_top with h|h
  · exact (ne ((H.map a).eq_bot_iff_forall.mp h (a z) ⟨z,hz,rfl⟩)).elim
  · exact (show s ∈ H.map a by rw [h]; exact Subgroup.mem_top _)

variable (g : J → K →* S) (sur : ∀ i, Function.Surjective (g i))
    (inj : Function.Injective (fun i => (g i).ker))
    (nc : ¬ ∀ a b : S, a*b = b*a)

def mute (g : J → K →* S) (s : Finset J) := ⨅ i : s, (g i.val).ker

instance mute_normal (g : J → K →* S) (s : Finset J) : (mute g s).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

omit [Finite S] [IsSimpleGroup S] in
theorem mute_mem (s : Finset J) (k : K) : k ∈ mute g s ↔ ∀ i ∈ s, g i k = 1 := by
  simp [mute,Subgroup.mem_iInf,MonoidHom.mem_ker]

include sur inj nc
theorem isolate (s : Finset J) (i : J) (hi : i ∉ s) (v : S) :
    ∃ k : K, (∀ j ∈ s, g j k = 1) ∧ g i k = v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    obtain ⟨k,h⟩ := sur i v
    exact ⟨k,by simp,h⟩
  | @insert j s _ ih =>
    simp only [Finset.mem_insert,not_or] at hi
    push_neg at nc
    obtain ⟨a,b,hab⟩ := nc
    obtain ⟨x,hx,ha⟩ := ih hi.2 a
    have hn : ¬ (g j).ker ≤ (g i).ker := fun h =>
      hi.1 (inj (same_ker_of_le _ _ (sur j) (sur i) h).symm)
    obtain ⟨z,hz,hne⟩ := Set.not_subset.mp hn
    obtain ⟨y,hy,hb⟩ := onto_if_visible _ (sur i) _ z hz hne b
    let w := x*y*(y*x)⁻¹
    have hw : w ∈ mute g (insert j s) := by
      rw [mute_mem]
      intro l hl
      rcases Finset.mem_insert.mp hl with h|h
      · subst l
        simp [w,MonoidHom.mem_ker.mp hy]
      · simp [w,hx l h]
    have hnw : g i w ≠ 1 := by
      intro he
      apply hab
      apply mul_inv_eq_one.mp
      simpa only [w,map_mul,map_inv,ha,hb] using he
    obtain ⟨k,hk,he⟩ := onto_if_visible _ (sur i) _ w hw hnw v
    exact ⟨k,(mute_mem g _ _).mp hk,he⟩

theorem interpolate (s : Finset J) (v : J → S) : ∃ k : K, ∀ i ∈ s, g i k = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,he⟩ := isolate g sur inj nc s i hi ((g i x)⁻¹ * v i)
    refine ⟨x*y,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with h|h
    · subst j; rw [map_mul,he,mul_inv_cancel_left]
    · rw [map_mul,hx j h,hy j h,mul_one]

theorem product_onto [TopologicalSpace K] [CompactSpace K]
    (cl : ∀ i s, IsClosed {x | g i x = s}) (v : J → S) : ∃ k : K, ∀ i, g i k = v i := by
  let t (i : J) := {x : K | g i x = v i}
  have ok (u : Finset J) : (Set.univ ∩ ⋂ i ∈ u, t i).Nonempty := by
    obtain ⟨x,hx⟩ := interpolate g sur inj nc u v
    exact ⟨x,Set.mem_univ _,Set.mem_iInter₂.mpr hx⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty t (fun i => cl _ _) ok
  exact ⟨x,Set.mem_iInter.mp hx⟩

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftMotion
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {E Γ S : Type} [Group E] [CommGroup Γ] [Group S] {K : Subgroup E} [K.Normal]
    (q : K →* S)

def label (a : E) := (shifts q a).ker
def Near (a b : E) := ∃ t : S, ∀ z, shifts q a z = t * shifts q b z * t⁻¹

variable {q} {a b c : E}

theorem Near.refl (q : K →* S) (a : E) : Near q a a :=
  ⟨1,by simp⟩

theorem Near.symm (h : Near q a b) : Near q b a := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s⁻¹,fun z => by simp [hs,mul_assoc]⟩

theorem Near.trans (h : Near q a b) (k : Near q b c) : Near q a c := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨s*t,fun z => by simp [hs,ht,mul_assoc]⟩

theorem Near.same (h : Near q a b) : label q a = label q b := by
  obtain ⟨s,hs⟩ := h
  ext z
  simp [label,MonoidHom.mem_ker,hs]

theorem shifts_mul (q : K →* S) (a b : E) (z : K) :
    shifts q (a*b) z = shifts q a (ad K b z) := by
  change q (ad K (a*b) z) = _
  rw [ad_mul]; rfl

theorem Near.right (h : Near q a b) (d : E) : Near q (a*d) (b*d) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun z => by rw [shifts_mul,shifts_mul,hs]⟩

theorem label_right (h : label q a = label q b) (d : E) :
    label q (a*d) = label q (b*d) := by
  ext z
  change shifts q _ z = 1 ↔ shifts q _ z = 1
  rw [shifts_mul,shifts_mul]
  change ad K d z ∈ label q a ↔ ad K d z ∈ label q b
  rw [h]

theorem label_cancel (d : E) (h : label q (a*d) = label q (b*d)) :
    label q a = label q b := by simpa using label_right h d⁻¹

theorem near_mod (q : K →* S) (a : E) {b c : E} (h : b / c ∈ K) :
    Near q (a*b) (a*c) := by
  let k : K := ⟨b/c,h⟩
  have e (z : K) : ad K b z = k * ad K c z * k⁻¹ := by
    apply Subtype.ext
    simp [ad,k,div_eq_mul_inv,mul_assoc]
  refine ⟨shifts q a k,fun z => ?_⟩
  rw [shifts_mul,shifts_mul,e,map_mul,map_mul,map_inv]

variable (q) {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
include hm

theorem near_one (a : E) : Near q (a*f 1) a := by
  have h : f 1 / (1:E) ∈ K := by simpa using hm 1 1
  simpa using near_mod q a h

theorem near_mul (a : E) (x y : Γ) : Near q (a * f x * f y) (a * f (x*y)) := by
  rw [mul_assoc]
  exact near_mod q a (hm x y)

theorem near_pow (a : E) (x : Γ) (n : ℕ) : Near q (a * f x ^ n) (a * f (x^n)) := by
  obtain ⟨s,hs⟩ := as_hom hm
  apply near_mod
  apply QuotientGroup.eq_iff_div_mem.mp
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  rw [map_pow,← hs,← hs,map_pow]

def loops (a : E) (hm : ∀ x y, f x * f y / f (x*y) ∈ K) : Subgroup Γ where
  carrier := {x | label q (a*f x) = label q a}
  one_mem' := (near_one q hm a).same
  mul_mem' := by
    intro x y hx hy
    exact (near_mul q hm a x y).same.symm.trans ((label_right hx (f y)).trans hy)
  inv_mem' := by
    intro x hx
    have h := (near_mul q hm a x x⁻¹).same
    rw [mul_inv_cancel,label_right hx] at h
    exact h.trans (near_one q hm a).same

theorem loops_shift (a : E) (x y : Γ) : x ∈ loops q (a * f y) hm ↔ x ∈ loops q a hm := by
  change label q (a*f y*f x) = label q (a*f y) ↔ label q (a*f x) = label q a
  rw [(near_mul q hm a y x).same,mul_comm y x,← (near_mul q hm a x y).same]
  exact ⟨label_cancel (f y),fun h => label_right h _⟩

theorem loops_eq (a b : E) (h : label q a = label q b) : loops q a hm = loops q b hm := by
  ext x
  change label q (a*f x) = label q a ↔ label q (b*f x) = label q b
  rw [label_right h,h]

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftTorsion
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {Γ : Type} [CommGroup Γ] [Group.FG Γ]

theorem fg_sub (H : Subgroup Γ) : Group.FG H := by
  letI : Module.Finite ℤ (Additive Γ) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let r : Additive H →+ Additive Γ := H.subtype.toAdditive
  have hf : Module.Finite ℤ (Additive H) := Module.Finite.of_injective r.toIntLinearMap
    (fun a b h => Additive.toMul.injective (Subtype.ext h))
  exact AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp hf)

theorem uniform_torsion (Γ : Type) [CommGroup Γ] [Group.FG Γ] :
    ∃ d : ℕ, 0 < d ∧ ∀ x : Γ, IsOfFinOrder x → x ^ d = 1 := by
  let T := CommGroup.torsion Γ
  letI : Group.FG T := fg_sub T
  letI : Finite T := by
    apply CommGroup.finite_of_fg_torsion
    intro x
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp
      ((CommGroup.mem_torsion Γ _).mp x.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext e⟩
  exact ⟨Nat.card T,Nat.card_pos,fun x hx => congrArg Subtype.val
    (pow_card_eq_one' (x := (⟨x,(CommGroup.mem_torsion Γ x).mpr hx⟩ : T)))⟩

theorem uniform_root (H : Subgroup Γ) : ∃ d : ℕ, 0 < d ∧ ∀ x : Γ,
    (∃ n : ℕ, 0 < n ∧ x ^ n ∈ H) → x ^ d ∈ H := by
  obtain ⟨d,hd,h⟩ := uniform_torsion (Γ ⧸ H)
  refine ⟨d,hd,?_⟩
  rintro x ⟨n,hn,hx⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' H (x ^ d) = _
  rw [map_pow]
  apply h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn, by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hx⟩

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftOuter
section
/-! Equal kernels in a finite simple quotient differ by an automorphism.
Over a fixed power lattice all loops induce inner automorphisms. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {E Γ S : Type} [Group E] [CommGroup Γ] [Group S] {K : Subgroup E} [K.Normal]
    (q : K →* S)

theorem shift_surj (sur : Function.Surjective q) (a : E) : Function.Surjective (shifts q a) :=
  sur.comp (ad K a).surjective

theorem loop_power [Finite S] (sur : Function.Surjective q) (a b : E)
    (h : label q (a*b) = label q a) :
    Near q (a*b ^ Nat.card (MulAut S)) a := by
  obtain ⟨u,hu⟩ := same_ker_auto (shifts q a) (shifts q (a*b)) (shift_surj q sur _)
    (shift_surj q sur _) (le_of_eq h.symm)
  have induction_step (n : ℕ) (z : K) :
      shifts q (a*b^n) z = (u^n) (shifts q a z) := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,← mul_assoc,shifts_mul,ih,MulAut.mul_apply,← hu,shifts_mul]
  refine ⟨1,fun z => ?_⟩
  rw [induction_step,pow_card_eq_one']
  simp

variable {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
include hm

theorem common_root [Group.FG Γ] (seeds : Seeded q f) :
    ∃ d : ℕ, 0 < d ∧ ∀ (a : E) (x : Γ),
      (∃ n : ℕ, 0 < n ∧ x ^ n ∈ loops q a hm) → x ^ d ∈ loops q a hm := by
  obtain ⟨s,hs⟩ := seeds
  choose d hd h using fun a : E => uniform_root (loops q a hm)
  refine ⟨∏ i ∈ s, d i,Finset.prod_pos (fun i _ => hd i),?_⟩
  rintro a x ⟨n,hn,hx⟩
  obtain ⟨b,hb,y,eq⟩ := hs a
  have e : loops q a hm = loops q b hm := by
    rw [loops_eq q hm a (b*f y) (congrArg MonoidHom.ker eq)]
    ext z
    exact loops_shift q hm b z y
  rw [e] at hx ⊢
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem d hb
  rw [hr,pow_mul]
  exact (loops q b hm).pow_mem (h b x ⟨n,hn,hx⟩) r

theorem inner_loops [Finite S] [Group.FG Γ] (sur : Function.Surjective q) (seeds : Seeded q f) :
    ∃ D : ℕ, 0 < D ∧ ∀ (a : E) (x : Γ), label q (a * f (x^D)) = label q a →
      Near q (a * f (x^D)) a := by
  obtain ⟨d,pos,hd⟩ := common_root q hm seeds
  let m := Nat.card (MulAut S)
  have hp : 0 < d*m := Nat.mul_pos pos Nat.card_pos
  refine ⟨d*m,hp,fun a x h => ?_⟩
  have e : label q (a*f (x^d)) = label q a := hd a x ⟨_,hp,h⟩
  rw [pow_mul]
  exact (near_pow q hm a (x^d) m).symm.trans (loop_power q sur a _ e)

theorem near_paths (D : ℕ)
    (h : ∀ (a : E) (x : Γ), label q (a * f (x^D)) = label q a →
      Near q (a * f (x^D)) a)
    (a : E) (x y : Γ)
    (eq : label q (a * f (x^D)) = label q (a * f (y^D))) :
    Near q (a * f (x^D)) (a * f (y^D)) := by
  have ne : Near q (a * f (y^D) * f ((x/y)^D)) (a * f (x^D)) := by
    have hw := near_mul q hm a (y^D) ((x/y)^D)
    rw [← mul_pow,mul_div_cancel] at hw
    exact hw
  exact ne.symm.trans (h _ _ (ne.same.trans eq))

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftChart
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {E Γ S : Type} [Group E] [CommGroup Γ] [Group S] {K : Subgroup E} [K.Normal]
    (q : K →* S)

abbrev Labels := Set.range (label q)
def rep (i : Labels q) : E := Classical.choose i.property
theorem label_rep (i : Labels q) : label q (rep q i) = i.val := Classical.choose_spec i.property

def move (a : E) (i : Labels q) : Labels q := ⟨label q (rep q i * a),_,rfl⟩

theorem move_label (a : E) (i : Labels q) {b : E} (h : label q b = i.val) :
    label q (b*a) = (move q a i).val := by
  exact label_right (h.trans (label_rep q i).symm) _

theorem move_mul (a b : E) (i : Labels q) :
    move q b (move q a i) = move q (a*b) i := by
  apply Subtype.ext
  rw [← move_label q b (move q a i) (b := rep q i * a) rfl,mul_assoc]
  rfl

theorem move_mod {a b : E} (h : a / b ∈ K) (i : Labels q) :
    move q a i = move q b i := Subtype.ext (near_mod q _ h).same

variable {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
include hm

theorem move_power (D : ℕ) (x y : Γ) (i : Labels q) :
    move q (f (y ^ D)) (move q (f (x ^ D)) i) = move q (f ((x*y)^D)) i := by
  rw [move_mul,mul_pow]
  exact move_mod q (hm _ _) i

set_option maxHeartbeats 700000 in
theorem path_chart (D : ℕ)
    (loopsOk : ∀ (a : E) (x : Γ), label q (a * f (x^D)) = label q a →
      Near q (a * f (x^D)) a) :
    ∃ r : Labels q → E, (∀ i, label q (r i) = i.val) ∧
      ∀ i (x : Γ), Near q (r i * f x ^ D) (r (move q (f (x^D)) i)) := by
  let act (x : Γ) := move q (f (x^D))
  let orb (i : Labels q) := Set.range fun x => act x i
  have one (i : Labels q) : act 1 i = i := by
    unfold act
    rw [one_pow]
    exact Subtype.ext ((near_one q hm _).same.trans (label_rep q i))
  have mul (x y : Γ) (i : Labels q) : act y (act x i) = act (x*y) i :=
    move_power q hm D x y i
  have same (i : Labels q) (x : Γ) : orb (act x i) = orb i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,rfl⟩; exact ⟨_,(mul x y i).symm⟩
    · rintro _ ⟨y,rfl⟩; exact ⟨x⁻¹ * y,by dsimp only;rw [mul,mul_inv_cancel_left]⟩
  have hne (i) : (orb i).Nonempty := ⟨_,1,rfl⟩
  let b (i : Labels q) := (hne i).some
  have eb (i : Labels q) (x : Γ) : b (act x i) = b i := by
    unfold b
    congr 1
    exact same i x
  have path (i : Labels q) : ∃ x : Γ, act x (b i) = i := by
    obtain ⟨x,hx⟩ := (show b i ∈ orb i from (hne i).some_mem)
    change act x i = b i at hx
    refine ⟨x⁻¹,?_⟩
    rw [← hx,mul,mul_inv_cancel,one]
  choose u hu using path
  let r (i) := rep q (b i) * f ((u i)^D)
  have hr (i) : label q (r i) = i.val := congrArg Subtype.val (hu i)
  refine ⟨r,hr,fun i x => ?_⟩
  have step : Near q (r i * f x ^ D) (r (act x i)) := by
    have h : Near q (r i * f x ^ D) (rep q (b i) * f ((u i*x)^D)) := by
      rw [mul_pow]
      exact (near_pow q hm (r i) x D).trans (near_mul q hm (rep q (b i)) ((u i)^D) (x^D))
    apply h.trans
    unfold r
    rw [eb i x]
    apply near_paths q hm D loopsOk
    have ha := congrArg Subtype.val (show act (u i*x) (b i) = act x i by rw [← mul,hu])
    have hb := hr (act x i)
    unfold r at hb
    rw [eb i x] at hb
    exact ha.trans hb.symm
  exact step

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftCancel
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
variable {E Γ S J : Type} [Group E] [CommGroup Γ] [Group S] [IsSimpleGroup S]
    {K : Subgroup E} [K.Normal] (q : K →* S)

theorem trivial_center (nc : ¬ ∀ a b : S, a*b = b*a) : TrivialCenter S := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with h|h
  · intro a ha
    exact (Subgroup.center S).eq_bot_iff_forall.mp h a (Subgroup.mem_center_iff.mpr fun b => (ha b).symm)
  · exfalso
    exact nc fun a b => Subgroup.mem_center_iff.mp (show b ∈ Subgroup.center S by
      rw [h]; exact Subgroup.mem_top _) a

omit [IsSimpleGroup S] in
theorem detect_cut (sur : Function.Surjective q) (tc : TrivialCenter S)
    (r : J → E) (full : ∀ a, ∃ i, label q (r i) = label q a)
    {a b : E} (h : a/b ∈ K)
    (eq : ∀ i k, shifts q (r i) (ad K a k) = shifts q (r i) (ad K b k)) :
    QuotientGroup.mk' (cut q) a = QuotientGroup.mk' (cut q) b := by
  let c : K := ⟨a/b,h⟩
  have e (k : K) : ad K a k * c = c * ad K b k := by
    apply Subtype.ext
    simp [c,ad,div_eq_mul_inv,mul_assoc]
  have hz (i : J) : shifts q (r i) c = 1 := by
    apply tc
    intro s
    obtain ⟨z,rfl⟩ := shift_surj q sur (r i) s
    obtain ⟨k,rfl⟩ := (ad K b).surjective z
    rw [← map_mul,← e,map_mul,eq]
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (mem_cut q c).mpr
  intro t
  obtain ⟨i,hi⟩ := full t
  change c ∈ label q t
  rw [← hi]
  exact hz i

omit [IsSimpleGroup S] in
theorem lifted_comm {f : Γ → E} (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
    (x y : Γ) (D : ℕ) (u v : K) :
    u.val * f x ^ D * (v.val * f y ^ D) / (v.val * f y ^ D * (u.val * f x ^ D)) ∈ K := by
  obtain ⟨s,hs⟩ := as_hom hm
  apply QuotientGroup.eq_iff_div_mem.mp
  have e (z : K) : QuotientGroup.mk' K z.val = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  simp only [map_mul,e,map_pow,← hs,one_mul]
  rw [← map_pow,← map_pow,← map_mul,← map_mul,mul_comm]

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftInner
section
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting

variable {E Γ S I : Type} [Group E] [TopologicalSpace E] [CommGroup Γ]
    [Group.FG Γ] [Group S] [Finite S] [IsSimpleGroup S] [Fintype I]
    {K : Subgroup E} [K.Normal]

set_option maxHeartbeats 800000 in
theorem inner_layer (reg : Regular E) (compact : IsCompact (K : Set E))
    (C : Chart I Γ) (q : K →* S) (sur : Function.Surjective q)
    (cl : ∀ s, IsClosed {x | q x = s})
    (nc : ¬ ∀ a b : S, a*b = b*a)
    (f : Γ → E) (hm : ∀ x y, f x * f y / f (x*y) ∈ K)
    (seeds : Seeded q f) : Corrects q f C := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨D,pos,loopsOk⟩ := inner_loops q hm sur seeds
  obtain ⟨r,hr,hpath⟩ := path_chart q hm D loopsOk
  let m (x : Γ) := move q (f (x^D))
  have comm (x y : Γ) (i : Labels q) : m y (m x i) = m x (m y i) := by
    unfold m
    rw [move_power q hm,move_power q hm,mul_comm]
  let g (i : Labels q) := shifts q (r i)
  have ginj : Function.Injective (fun i => (g i).ker) := by
    intro i j h
    exact Subtype.ext ((hr i).symm.trans (h.trans (hr j)))
  have gonto (v : Labels q → S) : ∃ k : K, ∀ i, g i k = v i :=
    product_onto g (fun i => shift_surj q sur _) ginj nc
      (fun i s => (cl s).preimage (cont_ad reg (r i))) v
  have pure (x : Γ) : ∃ k : K, ∀ i z, g i (ad K (k.val * f x ^ D) z) = g (m x i) z := by
    choose t ht using fun i => (show ∃ s, ∀ z, shifts q (r i * f x ^ D) z =
      s * g (m x i) z * s⁻¹ from hpath i x)
    obtain ⟨k,hk⟩ := gonto (fun i => (t i)⁻¹)
    refine ⟨k,fun i z => ?_⟩
    have e (u : K) : ad K k.val u = k * u * k⁻¹ := rfl
    have eq : g i (ad K (f x ^ D) z) = t i * g (m x i) z * (t i)⁻¹ :=
      (shifts_mul q _ _ _).symm.trans (ht i z)
    rw [ad_mul,e,map_mul,map_mul,map_inv,hk,eq]
    simp [mul_assoc]
  choose u hu using pure
  refine ⟨D,pos,fun i => u (C.axis i),fun i j => ?_⟩
  let a (x : Γ) := (u x).val * f x ^ D
  change QuotientGroup.mk' (cut q) (a (C.axis i)) * QuotientGroup.mk' (cut q) (a (C.axis j)) =
    QuotientGroup.mk' (cut q) (a (C.axis j)) * QuotientGroup.mk' (cut q) (a (C.axis i))
  rw [← map_mul,← map_mul]
  have full (b : E) : ∃ i, label q (r i) = label q b := ⟨⟨_,b,rfl⟩,hr _⟩
  apply detect_cut q sur (trivial_center nc) r full (lifted_comm hm _ _ _ _ _)
  intro l k
  change g l (ad K _ k) = g l (ad K _ k)
  rw [ad_mul,ad_mul K ((u (C.axis j)).val * _),hu,hu,hu,hu,comm]

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.LiftMain
section
/-! Virtual sections for extensions with a compact kernel detected by
finitely many orbits of finite quotient maps. The ambient extension need
only have a topology in which conjugation by each element is continuous. -/
open scoped Classical
noncomputable section
namespace Dynamics.Joint.Lifting
open Dynamics.JointRotation Dynamics.Joint.Strip

theorem simple_layers {Γ I E : Type} [CommGroup Γ] [Group.FG Γ] [UniqueProds Γ]
    [Fintype I] [Group E] [TopologicalSpace E] (C : Chart I Γ) (reg : Regular E) :
    SimpleLayers C E := by
  intro K n hK S gs fs ss q sur cl f hm seeds
  by_cases comm : ∀ a b : S, a * b = b * a
  · letI : CommGroup S := { gs with mul_comm := comm }
    exact abelian_layer reg hK C q cl f hm seeds
  · exact inner_layer reg hK C q sur cl comm f hm seeds

def free_chart (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Chart (Module.Free.ChooseBasisIndex ℤ M) (Multiplicative M) :=
  let b := Module.Free.chooseBasis ℤ M
  { axis := fun i => Multiplicative.ofAdd (b i)
    coeff := fun i x => b.repr x.toAdd i
    add := fun i x y => by rw [toAdd_mul,map_add]; rfl
    reconstruct := fun x => by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod,toAdd_zpow]
      exact b.sum_repr x.toAdd }

theorem grid_section {J : Type} [Fintype J] (N : Names J) {E : Type} [Group E]
    [TopologicalSpace E] {I : Type} [Fintype I] {T : I → Type}
    [∀ j, Group (T j)] [∀ j, Finite (T j)]
    (π : E →* Grid N.coords) (r : ∀ j, π.ker →* T j)
    (reg : Regular E) (sur : Function.Surjective π)
    (compact : IsCompact (π.ker : Set E)) (rc : ∀ j t, IsClosed {x | r j x = t})
    (sep : ∀ x : π.ker, (∀ j e, r j (ad π.ker e x) = 1) → x = 1) :
    ∃ D : ℕ, 0 < D ∧ ∃ s : Grid N.coords →* E, ∀ x, π (s x) = x ^ D := by
  letI := grid_fg N
  let C := free_chart (∀ j, Joint.Strip.Lattice (N.coords.I j))
  exact section_of_layers π C r reg sur compact rc sep (simple_layers C reg)

end Dynamics.Joint.Lifting
end
end

-- Source module Dynamics.RotCompactFinal
section
/-! # Virtual simultaneous lifting for the full label grid -/
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip Dynamics.Joint.Lifting

/-- Individual lifts of the grid translations suffice for a single
linear action after taking a common positive power. -/
theorem powerLift {J : Type} [Fintype J] (N : Names J)
    (g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P)
    (lift : ∀ v, Lifts N.blocks (combine g v)) : PowerLift N g := by
  apply powerLift_of_sections N g _ lift
  intro E instE top I fi T gt ft π r
  exact grid_section N π r

end Dynamics.JointRotation
end
end

-- Source module Dynamics.CoreJoint
section
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation
open Dynamics.Joint.Strip
variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

theorem excludes_transport (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ) : ¬ LocalWitness ρ :=
  excludes_local_narrow hl hc boxes (fun N g => grid_tests N g (powerLift N g))

theorem initial_of_failure (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {V : ι → Equiv.Perm Y} (he : ∀ i, Ergodic (V i) ν)
    (hi : ∀ i, Measurable ⇑(V i)⁻¹) (co : ∀ i j, Commute (V i) (V j))
    {f : ι → Y → ℂ} (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1)
    (bad : ¬ Tendsto (fun n => ∫ x, ‖average (ρ n) V f x - ∏ i, ∫ y, f i y ∂ν‖ ^ 2 ∂ν)
      atTop (𝓝 0)) : Join.Initial ν V ρ := by
  have hp : PairTests ν V ρ :=
    fun i j ne x y hx hy => ((pair_spectra ν V he hi co i j ne x y hx hy).limit hl hc).2
  have pk : PureTests ν V ρ := fun g hg bg =>
    (doubled_iff hl he hi (fun i => (hg i).1.1) bg).mpr (pure_point hl hc he hi hg)
  exact Join.initial hl he hi co hp pk (f := f) (fun i => ⟨hf i,1,zero_le_one,hb i⟩)
    (fun hd => bad ((doubled_iff hl he hi hf hb).mp hd))

theorem criterion_from_joining (hl : ∀ n, Law (ρ n))
    (transport : ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
      (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
      Join.Initial ν V ρ → LocalWitness ρ) :
    Global ρ ↔ Cancels ρ := by
  refine ⟨necessity,?_⟩
  intro hc Y _ ν _ V he hi co f hf hb
  by_contra bad
  exact excludes_transport hl hc (transport ν V he hi co
    (initial_of_failure hl hc he hi co hf hb bad))

end Dynamics.JointRotation
end
end

-- Source module Dynamics.AdvanceBridge
section
/-! Reducing the obstruction in the global criterion to the profile
construction on a single extension. The domination required below is
pointwise in the layout and has no asymptotic positivity assumption. -/

open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip.Labels
set_option synthInstance.maxSize 768
variable {ι X : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

/-- A finite family of state events controlling one specific tensor. The
geometric data live on the state space and need not be selected measurably
over a space of possible lattices. -/
def StateCover (H : PairTimes ι → ℂ) (ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι ⊕ ι)
    (W A : Type) (_ : Fintype A) (_ : MeasurableSpace W)
    (m : Measure W) (_ : IsProbabilityMeasure m)
    (D : A → Setting J W) (E : A → PairTimes ι → Set W),
    (∀ a, (D a).Geometry m) ∧ (∀ a, (D a).MarkedInput m) ∧
    (∀ a x, MeasurableSet (E a x)) ∧
    (∀ a x, ∀ᵐ w ∂m, w ∈ E a x → (D a).Sample w (readSlots e x)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ p, ‖H p‖ ≤ ε + C * ∑ a, m.real (E a p)

theorem StateCover.score {H : PairTimes ι → ℂ} {ε : ℝ} (h : StateCover H ε) :
    ScoreCover H ε := by
  obtain ⟨J,_,e,W,A,_,_,m,_,D,E,geo,mark,meas,ret,C,hC,hb⟩ := h
  exact score_of_sample_bound e D E geo mark meas ret hC hb

variable {K I B : Type} [MeasurableSpace K] [MeasurableSpace B] [TopologicalSpace K]
  [TopologicalSpace.MetrizableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  {g : PairTimes ι → ProbabilityMeasure (Slots ι → K)}
  {k : ProbabilityMeasure (Slots ι → K)} {u : Ultrafilter ℕ}

/-- An admissible test on the individual law and an extension carrying all
original layout actions. Only terms with a common positive profile need
the pointwise estimate. Both the finite approximation and all density
claims here are independent of the sequence of sampling laws. -/
def ProfileModel (g : PairTimes ι → ProbabilityMeasure (Slots ι → K))
    (k : ProbabilityMeasure (Slots ι → K)) (τ : Measure B) (P : I → Set B) (b : B) : Prop :=
  ∃ (f : Tests ι K) (Y : Type) (_ : MeasurableSpace Y)
    (η : Measure Y) (_ : IsProbabilityMeasure η)
    (x : Y → K) (T : PairTimes ι → Slots ι → Y → Y) (ψ : Slots ι → I → Y → ℂ),
    (∀ i, BM (f i)) ∧ tensorValue f k ≠ 0 ∧ Measurable x ∧
    (∀ a i, MeasurePreserving (T a i) η η) ∧
    (∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a : Measure (Slots ι → K))) ∧
    (∀ i j, BM (ψ i j)) ∧
    (∀ i, ProfileSpan η P b (f i ∘ x) (ψ i)) ∧
    ∀ (E : Finset I) (w : Slots ι → I), (∀ j ∈ E, b ∈ P j) →
      0 < τ {y | ∀ j ∈ E, y ∈ P j} → (∀ i, w i ∈ E) →
      let H := fun a => ∫ y, ∏ i, ψ i (w i) (T a i y) ∂η
      CountablePieces H ∨ ∀ ε > 0, StateCover H ε

theorem ProfileModel.witness {τ : Measure B} {P : I → Set B} {b : B}
    (h : ProfileModel g k τ P b)
    (hl : ∀ n, Law (ρ n)) (hu : (u : Filter ℕ) ≤ atTop)
    (occ : Occurs (fun n => twice (ρ n)) u g k)
    {m : Measure K} [IsProbabilityMeasure m] (hs : Sides m k) (hg : ∀ a, Sides m (g a))
    (hp : RobustProfiles τ P b) : LocalWitness ρ := by
  obtain ⟨f,Y,_,η,_,x,T,ψ,hf,hn,hx,hT,lift,hψ,hd,cover⟩ := h
  obtain ⟨E,w,hE,hpos,hw,h⟩ := occ.common_terms (fun n => double_prob (q := ρ n) (hl n))
    hu hs hg hf hn hx hT lift hp ψ hψ (fun i => (hd i).slotApprox (hψ i))
  refine (rotation_of_score_cover hl h ?_).toLocalWitness hl
  intro ε hε
  rcases cover E w hE hpos hw with hc | hc
  · exact hc.score hε
  · exact (hc ε hε).score

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}

/-- Every field is constructed from the initial data. Under cancellation
the stronger restrictions on both sides hold for the same tuple and ultrafilter. -/
structure Obstruction (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X)
    (ρ : ℕ → Times ι → ℝ) where
  initial : Initial μ U ρ
  u : Ultrafilter ℕ
  s : Finset (Slots ι)
  v : Tests ι X
  i : Slots ι
  R : ℝ
  hb : ∀ j x, ‖v j x‖ ≤ R
  hu : ∀ j, Pres μ (U j)
  hc : Measurable (encode U hb)
  ν : Measure (Slots ι → Model U R)
  minimal : Minimal μ U ρ u s
  active : i ∈ s
  bounded : ∀ j, BM (v j)
  centered : ∀ j ∈ s, (∫ x, v j x ∂μ) = 0
  marked : ¬ Approx μ (useMap U i) (v i)
  signal : moment μ U ρ u s v ≠ 0
  probability : IsProbabilityMeasure ν
  graph : GraphLimit μ U ρ u (encode U hb) ν
  proper : ∀ t, t ⊂ s → ν.map (fun y (j : t) => y j.val) = Measure.pi (fun _ : t => μ.map (encode U hb))
  nested : NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν
  left : Cancels ρ → HardSide μ U s v (max R 1) Sum.inl
  right : Cancels ρ → HardSide μ U s v (max R 1) Sum.inr

theorem Initial.obstruction (h : Initial μ U ρ) (hl : ∀ n, Law (ρ n))
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ j k, Commute (U j) (U k)) : Nonempty (Obstruction μ U ρ) := by
  obtain ⟨_,u,s,v,i,R,hb,hu,hcode,ν,_,hs,ha,hv,hz,hm,hn,hp,hg,hprop,hdis,_⟩ :=
    h.marked_law hl (fun j => Pres.of_ergodic (he j) (hi j))
  have both (hc : Cancels ρ) := hard_sides hl hc he hi co hs.1 hv hz hn (max R 1) (le_max_right _ _)
    (fun j x => (hb j x).trans (le_max_left _ _))
  exact ⟨⟨h,u,s,v,i,R,hb,hu,hcode,ν,hs,ha,hv,hz,hm,hn,hp,hg,hprop,hdis,fun hc => (both hc).1,fun hc => (both hc).2⟩⟩

end Dynamics.JointRotation.Join
end
end
