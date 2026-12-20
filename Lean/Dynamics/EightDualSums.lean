import Dynamics.EightDualModel
import Dynamics.NextFactorDensity

/-! # Extending the exact character test to its algebra
On finite sums the correlations are eventually equal to the product
of the means. No uniform choice of the last exceptional time is needed. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 1550000

variable {X R : Type} [AddCommGroup R] {χ : R → X → ℂ}

inductive Waves (χ : R → X → ℂ) : (X → ℂ) → Prop where
  | atom (c : ℂ) (a : R) : Waves χ (fun x => c * χ a x)
  | add {p q} : Waves χ p → Waves χ q → Waves χ (p+q)

theorem Waves.mul (hm : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    {p q : X → ℂ} (h : Waves χ p) (k : Waves χ q) : Waves χ (p*q) := by
  induction h with
  | add _ _ hi hj => rw [add_mul]; exact .add hi hj
  | atom c a =>
    induction k with
    | add _ _ hi hj => rw [mul_add]; exact .add hi hj
    | atom d b =>
      convert Waves.atom (χ := χ) (c*d) (a+b) using 1
      funext x
      simp only [Pi.mul_apply,hm]
      ring

theorem Waves.conj (hn : ∀ a x, χ (-a) x = star (χ a x))
    {p : X → ℂ} (h : Waves χ p) : Waves χ (star p) := by
  induction h with
  | add _ _ hi hj => rw [star_add]; exact .add hi hj
  | atom c a =>
    convert Waves.atom (χ := χ) (star c) (-a) using 1
    funext x
    simp only [Pi.star_apply,hn,star_mul,mul_comm]

variable [TopologicalSpace X]

structure Waves.System (χ : R → X → ℂ) : Prop where
  cont : ∀ a, Continuous (χ a)
  zero : ∀ x, χ 0 x = 1
  mul : ∀ a b x, χ (a+b) x = χ a x * χ b x
  neg : ∀ a x, χ (-a) x = star (χ a x)
  sep : ∀ x y : X, x ≠ y → ∃ a, χ a x ≠ χ a y

def Waves.alg (s : System χ) : StarSubalgebra ℂ C(X,ℂ) where
  carrier := {p | Waves χ p}
  mul_mem' hp hq := Waves.mul s.mul hp hq
  add_mem' hp hq := Waves.add hp hq
  algebraMap_mem' c := by
    change Waves χ (fun _ => c)
    simpa only [s.zero,mul_one] using Waves.atom (χ := χ) c 0
  star_mem' hp := Waves.conj s.neg hp

theorem Waves.separates (s : System χ) : (alg s).SeparatesPoints := by
  intro x y hxy
  obtain ⟨a,ha⟩ := s.sep x y hxy
  have hw : Waves χ (χ a) := by
    simpa only [one_mul] using Waves.atom (χ := χ) 1 a
  exact ⟨_,⟨⟨χ a,s.cont a⟩,hw,rfl⟩,ha⟩

theorem Waves.cont (s : System χ) {p : X → ℂ} (h : Waves χ p) : Continuous p := by
  induction h with
  | atom _ _ => exact continuous_const.mul (s.cont _)
  | add _ _ i j => exact i.add j

variable [MeasurableSpace X] {μ : Measure X}

def Factorizes (μ : Measure X) (T S : ℕ → X → X) (p q : X → ℂ) : Prop :=
  ∀ᶠ n in atTop, (∫ x, p (T n x) * q (S n x) ∂μ) = (∫ x, p x ∂μ) * (∫ x, q x ∂μ)

namespace Factorizes
variable {T S : ℕ → X → X} {p q g : X → ℂ}

omit [TopologicalSpace X] in
theorem swap (h : Factorizes μ T S p q) : Factorizes μ S T q p := by
  filter_upwards [h] with n hn
  simp_rw [mul_comm (q _),mul_comm (∫ x, q x ∂μ)]
  exact hn

omit [TopologicalSpace X] in
theorem scale (h : Factorizes μ T S p q) (c : ℂ) : Factorizes μ T S (fun x => c*p x) q := by
  filter_upwards [h] with n hn
  simp only [mul_assoc,integral_const_mul,hn]

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

theorem plus (t : ∀ n, Continuous (T n)) (u : ∀ n, Continuous (S n))
    (cp : Continuous p) (cg : Continuous g) (cq : Continuous q)
    (h : Factorizes μ T S p q) (h' : Factorizes μ T S g q) :
    Factorizes μ T S (p+g) q := by
  have hi {f : X → ℂ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  filter_upwards [h,h'] with n hn hn'
  simp only [Pi.add_apply,add_mul]
  erw [integral_add (hi ((cp.comp (t n)).mul (cq.comp (u n))))
    (hi ((cg.comp (t n)).mul (cq.comp (u n)))),integral_add (hi cp) (hi cg),
    add_mul,hn,hn']

theorem linear (s : Waves.System χ) (t : ∀ n, Continuous (T n)) (u : ∀ n, Continuous (S n))
    (atom : ∀ a, Factorizes μ T S (χ a) q) (cq : Continuous q) (hp : Waves χ p) :
    Factorizes μ T S p q := by
  induction hp with
  | atom c a => exact (atom a).scale c
  | add h k i j => exact plus t u (Waves.cont s h) (Waves.cont s k) cq i j

theorem bilinear (s : Waves.System χ) (t : ∀ n, Continuous (T n)) (u : ∀ n, Continuous (S n))
    (atom : ∀ a b, Factorizes μ T S (χ a) (χ b)) (hp : Waves χ p) (hq : Waves χ q) :
    Factorizes μ T S p q :=
  linear s t u (fun a =>
    (linear s u t (fun b => (atom a b).swap) (s.cont a) hq).swap) (Waves.cont s hq) hp

end Factorizes
end Dynamics.ThreeDot
