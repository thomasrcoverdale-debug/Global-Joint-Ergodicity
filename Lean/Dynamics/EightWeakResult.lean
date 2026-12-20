import Dynamics.EightDualAC
import Dynamics.EightWeakSigned
import Dynamics.EightWeakLimits

/-! # Counterexample to the all-weak criterion

This is the implication from WD and WP to WJ in Definition 8.1 and
Question 8.3 of arXiv:2506.20459 and the wording of Problem 20 in
arXiv:2603.18974. The two sequences are equal to the integer part of
the base-two logarithm. Membership in a Hardy field is external to
this formalization. Strong product ergodicity fails in the example. -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace ENNReal
noncomputable section
namespace Dynamics.ThreeDot
open JointRotation JointRotation.Offset
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2500

/-- The actual triple-correlation average. The sum runs over 1 through N
via the convention that time n is the floor of log₂(n+1). -/
def observed {X : Type} [MeasurableSpace X] (μ : Measure X)
    (U V : Equiv.Perm X) (h : X → ℂ) (N : ℕ) : ℂ :=
  (N:ℂ)⁻¹ * ∑ n ∈ range N,
    ∫ x, h x * h ((U ^ time n) x) * h ((V ^ time n) x) ∂μ

theorem observed_eq {X : Type} [MeasurableSpace X] (μ : Measure X)
    (U V : Equiv.Perm X) (h : X → ℂ) :
    observed μ U V h = logAvg (fun k => ∫ x, h x * h ((U ^ k) x) * h ((V ^ k) x) ∂μ) := by
  funext N
  simp only [observed,pow_time,logAvg]

theorem Example.endpoints {X : Type} [MeasurableSpace X] {μ : Measure X}
    {U V : Equiv.Perm X} {h : X → ℂ} (a : Example μ U V h) :
    Tendsto (fun j : ℕ => observed μ U V h (2^(2^j+1)-1)) atTop (𝓝 (1/2:ℂ)) ∧
    Tendsto (fun j : ℕ => observed μ U V h (2^(2^(j+1))-1)) atTop (𝓝 0) := by
  rw [observed_eq]
  exact sharp_limits (f := fun k => ∫ x, h x * h ((U ^ k) x) * h ((V ^ k) x) ∂μ) a.triple

theorem signed_not_ac :
    ¬ SubsequenceAC (Kuca.empirical (fun n : ℕ => fun _ : Fin 2 => time n)) := by
  simp only [time,← time_floor]
  exact log_not_ac

/-- An actual probability-preserving system. The two ordered difference
tests and the product test hold for all L² inputs. For the joint average
one real character used twice precludes any weak L² limit. -/
def Counterexample {X : Type} [MeasurableSpace X] (μ : Measure X)
    (U V : Equiv.Perm X) (h : X → ℂ) : Prop :=
    StandardBorelSpace X ∧ IsProbabilityMeasure μ ∧
    Example μ U V h ∧
    WeakTest μ (fun n => U ^ time n * V ^ (-time n)) ∧
    WeakTest μ (fun n => V ^ time n * U ^ (-time n)) ∧
    WeakTest (μ.prod μ) (fun n => (U ^ time n).prodCongr (V ^ time n)) ∧
    ¬ WJ μ U V ∧
    (∃ f : Lp ℂ ∞ μ, f =ᵐ[μ] h ∧
      ¬ ∃ w : Lp ℂ 2 μ, ∀ g : Lp ℂ 2 μ,
        Tendsto (fun N => ⟪g,joint μ U V f f N⟫_ℂ) atTop (𝓝 ⟪g,w⟫_ℂ)) ∧
    Tendsto (fun j : ℕ => observed μ U V h (2^(2^j+1)-1)) atTop (𝓝 (1/2:ℂ)) ∧
    Tendsto (fun j : ℕ => observed μ U V h (2^(2^(j+1))-1)) atTop (𝓝 0) ∧
    ¬ StrongTest (μ.prod μ) (fun n => (U ^ time n).prodCongr (V ^ time n)) ∧
    ¬ SubsequenceAC (Kuca.empirical (fun n : ℕ => fun _ : Fin 2 => time n))

theorem Example.counterexample {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {U V : Equiv.Perm X} {h : X → ℂ}
    (a : Example μ U V h) : Counterexample μ U V h := by
  obtain ⟨d,d',p,_⟩ := a.weak_L2_failure
  exact ⟨inferInstance,inferInstance,a,d.difference a.commute,d'.difference a.commute.symm,
    p.product,a.not_WJ,a.no_joint_limit,a.endpoints.1,a.endpoints.2,a.not_SP,signed_not_ac⟩

end Dynamics.ThreeDot
