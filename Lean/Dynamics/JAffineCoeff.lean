import Dynamics.JDouble
import Mathlib.MeasureTheory.Group.Integral

/-! # Orthogonality for products of affine characters (Section 2.2)
Nonzero frequencies have zero integral by translation invariance. The
pullback formula can either be supplied for all integer powers or derived
from one affine step and the action on the dual. -/

open MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation
variable {ι K M G : Type} [Fintype ι] [AddCommGroup K] [AddCommGroup M]
    [CommGroup G] [DistribMulAction G M]

theorem affine_character_zero [MeasurableSpace K] [MeasurableAdd K]
    (μ : Measure K) [μ.IsAddLeftInvariant]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {m : M} (hm : m ≠ 0) :
    (∫ x, (χ m x : ℂ) ∂μ) = 0 := by
  obtain ⟨y,hy⟩ := sep m hm
  have h := integral_add_left_eq_self (μ := μ) (fun x => (χ m x : ℂ)) y
  simp only [value,Circle.coe_mul,integral_const_mul] at h
  by_contra hn
  exact hy (Circle.coe_eq_one.mp (mul_right_cancel₀ hn (h.trans (one_mul _).symm)))

omit [AddCommGroup K] in
theorem affine_character_sum {χ : M → K → Circle}
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x) (u : ι → M) (x : K) :
    (∏ i, (χ (u i) x : ℂ)) = (χ (∑ i, u i) x : ℂ) := by
  have hn : χ 0 x = 1 := by
    apply mul_left_cancel (a := χ 0 x)
    rw [← label, zero_add, mul_one]
  have go (s : Finset ι) :
      (∏ i ∈ s, (χ (u i) x : ℂ)) = (χ (∑ i ∈ s, u i) x : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp [hn]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,ih,label,Circle.coe_mul]
  exact go Finset.univ

omit [AddCommGroup K] in
theorem affine_tensor {χ : M → K → Circle}
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    {U : ι → Equiv.Perm K} {f : ι → K → ℂ} {a : ι → G} {u : ι → M}
    {factor : ι → ℤ → ℂ}
    (pull : ∀ i m x, f i ((U i ^ m) x) = factor i m * χ ((a i ^ m) • u i) x)
    (m : Times ι) (x : K) :
    tensor U f m x = (∏ i, factor i (m i)) * χ (∑ i, (a i ^ m i) • u i) x := by
  unfold tensor
  simp only [pull,Finset.prod_mul_distrib,affine_character_sum label]

theorem affine_covariance [MeasurableSpace K] [MeasurableAdd K]
    (μ : Measure K) [μ.IsAddLeftInvariant]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : ι → Equiv.Perm K} {f : ι → K → ℂ} {a : ι → G} {u : ι → M}
    {factor : ι → ℤ → ℂ}
    (pull : ∀ i m x, f i ((U i ^ m) x) = factor i m * χ ((a i ^ m) • u i) x)
    (p : PairTimes ι)
    (hne : (∑ i, (a i ^ p.1 i) • u i) ≠ (∑ i, (a i ^ p.2 i) • u i)) :
    covariance μ (tensor U f) 0 p = 0 := by
  have hd (m n : M) (x : K) :
      (χ m x : ℂ) * conj (χ n x : ℂ) = χ (m-n) x := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
    exact congrArg (fun z : Circle => (z : ℂ))
      (by rw [show χ m x = χ (m-n) x * χ n x by rw [← label,sub_add_cancel],mul_inv_cancel_right])
  unfold covariance
  simp only [sub_zero,affine_tensor label pull,map_mul]
  simp_rw [mul_mul_mul_comm (∏ i, factor i (p.1 i)) _ (conj (∏ i, factor i (p.2 i))),hd]
  rw [integral_const_mul,affine_character_zero μ value sep (sub_ne_zero.mpr hne),mul_zero]


/-- Integer iterates need no separate character hypothesis. Subtracting
the images of two points cancels the translation in every positive step.
Inverting the powers supplies the negative steps. -/
theorem affine_difference {χ : M → K → Circle} {U : Equiv.Perm K}
    {A : K ≃+ K} {b : K} {a : G}
    (aff : ∀ x, U x = b + A x)
    (dual : ∀ v y, χ v (A y) = χ (a • v) y)
    (m : ℤ) (u : M) (x y : K) :
    χ u ((U ^ m) x - (U ^ m) y) = χ ((a ^ m) • u) (x-y) := by
  have pos : ∀ (n : ℕ) (v : M) (x y : K),
      χ v ((U ^ n) x - (U ^ n) y) = χ ((a ^ n) • v) (x-y) := by
    intro n
    induction n with
    | zero => intro v s t; simp
    | succ k ih =>
      intro v s t
      rw [pow_succ' U, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, aff, aff,
        add_sub_add_left_eq_sub, ← map_sub,dual,ih,pow_succ a,mul_smul]
  cases m with
  | ofNat n => simpa using pos n u x y
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    have h := pos (n+1) ((a^(n+1))⁻¹ • u) ((U ^ (n+1))⁻¹ x) ((U ^ (n+1))⁻¹ y)
    rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,
      mul_inv_cancel,Equiv.Perm.one_apply,Equiv.Perm.one_apply,smul_inv_smul] at h
    exact h.symm

theorem affine_pullback {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    {U : Equiv.Perm K} {A : K ≃+ K} {b : K} {a : G}
    (aff : ∀ x, U x = b + A x)
    (dual : ∀ v y, χ v (A y) = χ (a • v) y)
    (m : ℤ) (u : M) (x : K) :
    (χ u ((U ^ m) x) : ℂ) = (χ u ((U ^ m) 0) : ℂ) * χ ((a ^ m) • u) x := by
  have h := affine_difference aff dual m u x 0
  rw [sub_zero] at h
  rw [← h, ← Circle.coe_mul, ← value, add_sub_cancel]

/-- Haar orthogonality for the actual affine maps from their one-step
translation and dual action, for all integer layouts. -/
theorem covariance_of_affine [MeasurableSpace K] [MeasurableAdd K]
    (μ : Measure K) [μ.IsAddLeftInvariant]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : ι → Equiv.Perm K} {A : ι → K ≃+ K} {b : ι → K} {a : ι → G}
    (aff : ∀ i x, U i x = b i + A i x)
    (dual : ∀ i v y, χ v (A i y) = χ ((a i) • v) y)
    (u : ι → M) (p : PairTimes ι)
    (hne : (∑ i, (a i ^ p.1 i) • u i) ≠ (∑ i, (a i ^ p.2 i) • u i)) :
    covariance μ (tensor U (fun i x => (χ (u i) x : ℂ))) 0 p = 0 :=
  affine_covariance μ value label sep
    (factor := fun i m => (χ (u i) ((U i ^ m) 0) : ℂ))
    (fun i m x => affine_pullback value (aff i) (dual i) m (u i) x) p hne

end Dynamics.JointRotation
