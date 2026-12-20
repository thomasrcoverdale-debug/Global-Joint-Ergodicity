import Dynamics.EightFamiliesWeights
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Fourier cancellation after division on a specified residue class

For any empirical sequence satisfying the Fourier hypothesis, any tuple
of positive periods and any fixed tuple of residues, retain the original
normalization and divide the times by their periods with Euclidean floor.
This includes negative times. The mass tends to the reciprocal number of
residue classes. Every nontrivial divided frequency tends to zero. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences.Residues
open Kuca
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1600

def root (q : ℕ) (z : Circle) := Circle.exp (Complex.arg z / q)
def omega (q : ℕ) := Circle.exp (2 * Real.pi / q)
def lift (q : ℕ) (z : Circle) (j : Fin q) : Circle := root q z * omega q ^ j.val

private theorem primitive {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (omega q : ℂ) q := by
  unfold omega
  rw [Circle.coe_exp,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp q hq.ne'

private theorem root_pow {q : ℕ} (hq : 0 < q) (z : Circle) :
    (root q z : ℂ) ^ q = z := by
  unfold root
  rw [Circle.coe_exp,← Complex.exp_nat_mul,← Complex.ofReal_natCast,
    ← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ (by positivity),
    ← Circle.coe_exp,Circle.exp_arg]

private theorem lift_one {q : ℕ} (hq : 0 < q) (z : Circle) (j : Fin q) :
    lift q z j = 1 ↔ z = 1 ∧ j.val = 0 := by
  have h : (↑(omega q ^ j.val) : ℂ) = (omega q : ℂ) ^ j.val :=
    map_pow Circle.coeHom _ _
  have e : ((lift q z j : ℂ) ^ q) = z := by
    rw [lift,Circle.coe_mul,h,mul_pow,← pow_mul,mul_comm j.val,pow_mul,
      (primitive hq).pow_eq_one,one_pow,mul_one,root_pow hq]
  constructor
  · intro a
    have b : z = 1 := Subtype.ext (by simpa [a] using e.symm)
    subst z
    refine ⟨rfl,?_⟩
    have c : (omega q : ℂ) ^ j.val = 1 := by
      rw [← h]
      have t := congrArg (fun w : Circle => (w:ℂ)) a
      simpa [lift,root] using t
    exact Nat.eq_zero_of_not_pos fun hj =>
      (primitive hq).pow_ne_one_of_pos_of_lt hj j.isLt c
  · rintro ⟨rfl,hj⟩
    simp [lift,root,hj]

theorem filter_one {q : ℕ} (hq : 0 < q) (z : Circle) (r : Fin q) (x : ℤ) :
    (∑ j : Fin q, (lift q z j : ℂ) ^ (x - r.val)) =
      (q:ℂ) * if x % q = r.val then (z:ℂ) ^ (x / q) else 0 := by
  let d := x - r.val
  have e (j : Fin q) : (lift q z j : ℂ) ^ d =
      (root q z : ℂ) ^ d * ((omega q : ℂ) ^ d) ^ j.val := by
    have hw : (↑(omega q ^ j.val) : ℂ) = (omega q : ℂ) ^ j.val := map_pow Circle.coeHom _ _
    rw [lift,Circle.coe_mul,hw,mul_zpow,← zpow_natCast (omega q : ℂ),
      ← zpow_mul (omega q : ℂ),mul_comm _ d,zpow_mul,zpow_natCast]
  change (∑ j : Fin q, (lift q z j : ℂ) ^ d) = _
  simp_rw [e,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases a : x % q = r.val
  · have b : d = (q:ℤ) * (x / q) := by
      have t := Int.emod_add_ediv x q
      unfold d
      omega
    rw [if_pos a,b,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,
      root_pow hq,(primitive hq).pow_eq_one]
    simp [mul_comm]
  have ne : (omega q : ℂ) ^ d ≠ 1 := by
    intro h
    have he : (r.val:ℤ) ≡ x [ZMOD q] :=
      Int.modEq_of_dvd (((primitive hq).zpow_eq_one_iff_dvd d).mp h)
    exact a ((show x % q = (r.val:ℤ) % q from he.symm).trans
      (Int.emod_eq_of_lt (by omega) (by omega)))
  have zero := geom_sum_mul ((omega q : ℂ)^d) q
  rw [← zpow_natCast ((omega q : ℂ)^d),← zpow_mul,mul_comm d,zpow_mul,zpow_natCast,
    (primitive hq).pow_eq_one,one_zpow,sub_self] at zero
  rw [(mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne),if_neg a,mul_zero,mul_zero]

variable {ι : Type} [Fintype ι] {a : ι → ℕ → ℤ}

def divided (a : ι → ℕ → ℤ) (q : ι → ℕ) (i : ι) (n : ℕ) := a i n / q i

def hit (a : ι → ℕ → ℤ) (q : ι → ℕ) (r : ∀ i, Fin (q i)) (n : ℕ) : Prop :=
  ∀ i, a i n % q i = (r i).val

def mass (q : ι → ℕ) : ℂ := (∏ i, (q i:ℂ))⁻¹

theorem shift (h : Fourier a) (r : ι → ℤ) (z : ι → Circle) :
    Tendsto (fun N => mean N (fun n => ∏ i, (z i : ℂ) ^ (a i (n+1)-r i))) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases nz : z = 1
  · subst z
    rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hp
    simp [mean,div_self,show (N:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  rw [if_neg nz]
  have t := (h z nz).div_const (∏ i, (z i : ℂ) ^ r i)
  rw [zero_div] at t
  refine t.congr fun N => ?_
  simp only [mean,zpow_sub₀ (Circle.coe_ne_zero _),prod_div_distrib,← sum_div]
  rw [div_right_comm]

theorem restricted (h : Fourier a) (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (r : ∀ i, Fin (q i)) (z : ι → Circle) :
    Tendsto (fun N => mean N (fun n => if hit a q r (n+1) then
      ∏ i, (z i : ℂ) ^ divided a q i (n+1) else 0)) atTop
      (𝓝 (if z = 1 then mass q else 0)) := by
  let θ (j : ∀ i, Fin (q i)) (i : ι) := lift (q i) (z i) (j i)
  let j₀ : ∀ i, Fin (q i) := fun i => ⟨0,hq i⟩
  have hz (j) : θ j = 1 ↔ z = 1 ∧ j = j₀ := by
    constructor
    · intro e
      have hs (i) := (lift_one (hq i) (z i) (j i)).mp (congrFun e i)
      exact ⟨funext fun i => (hs i).1,funext fun i => Fin.ext (hs i).2⟩
    · rintro ⟨e,rfl⟩
      exact funext fun i => (lift_one (hq i) _ _).mpr ⟨congrFun e i,rfl⟩
  have t := (tendsto_finset_sum univ fun j _ =>
    shift h (fun i => (r i).val) (θ j)).const_mul (mass q)
  have en : mass q * (∑ j, if θ j = 1 then (1:ℂ) else 0) =
      if z = 1 then mass q else 0 := by
    by_cases e : z = 1 <;> simp [hz,e]
  rw [en] at t
  refine t.congr fun N => ?_
  simp only [mean,← sum_div]
  rw [sum_comm,← mul_div_assoc,mul_sum]
  refine congrArg (· / (N:ℂ)) (sum_congr rfl fun n _ => ?_)
  unfold θ
  rw [← Fintype.prod_sum (fun i (j : Fin (q i)) => (lift (q i) (z i) j : ℂ) ^ (a i (n+1) - (r i).val))]
  simp_rw [fun i => filter_one (hq i),prod_mul_distrib]
  have pn : (∏ i, (q i:ℂ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast (hq i).ne'
  rw [mass,inv_mul_cancel_left₀ pn]
  by_cases hn : hit a q r (n+1)
  · rw [if_pos hn]
    exact prod_congr rfl fun i _ => if_pos (hn i)
  rw [if_neg hn]
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact prod_eq_zero (mem_univ i) (if_neg hi)

end Dynamics.JointRotation.Sequences.Residues
