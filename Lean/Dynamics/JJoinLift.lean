import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Bases

-- Source module Dynamics.JJoinSupport
section
/-! # Common projection and commutation (algebra in Lemma 7.2)
Use equation (12) on the adjoint-stable support. For the supported operators
the equality of the initial and final projections follows by associativity.
No compactness, spectral theorem, or operator topology enters this step. -/

namespace Dynamics.Joint.Support

variable {M : Type*} [Semigroup M] {S : Set M} {d : M → M}

structure Laws (S : Set M) (d : M → M) : Prop where
  stable : ∀ {a}, a ∈ S → d a ∈ S
  invol : ∀ {a}, a ∈ S → d (d a) = a
  square : ∀ {a b}, a ∈ S → b ∈ S → d b * a * b = a

namespace Laws
variable (h : Laws S d) {a b : M}
include h

theorem left (ha : a ∈ S) : d a * a * a = a := h.square ha ha

theorem right (ha : a ∈ S) : a * (a * d a) = a := by
  have e := h.square ha (h.stable ha)
  rw [h.invol ha, mul_assoc] at e
  exact e

theorem normal (ha : a ∈ S) : d a * a = a * d a := by
  calc
    d a * a = d a * (a * (a * d a)) := (congrArg (d a * ·) (h.right ha)).symm
    _ = d a * a * a * d a := by simp only [mul_assoc]
    _ = _ := by rw [h.left ha]

theorem source_right (ha : a ∈ S) (hb : b ∈ S) : a * (d b * b) = a := by
  have e : b * (d b * b) = b := by rw [h.normal hb, h.right hb]
  calc
    _ = d b * a * b * (d b * b) := by rw [h.square ha hb]
    _ = _ := by rw [mul_assoc, e, h.square ha hb]

theorem source_left (ha : a ∈ S) (hb : b ∈ S) : d b * b * a = a := by
  have e : d b * b * d b = d b := by
    have e' := h.left (h.stable hb)
    rw [h.invol hb, ← h.normal hb] at e'
    exact e'
  calc
    _ = d b * b * (d b * a * b) := by rw [h.square ha hb]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, e, h.square ha hb]

/-- The initial projections coincide throughout the support. -/
theorem common (ha : a ∈ S) (hb : b ∈ S) : d a * a = d b * b := by
  calc
    _ = (d a * a) * (d b * b) := by rw [mul_assoc,h.source_right ha hb]
    _ = _ := by rw [← mul_assoc, h.source_left (h.stable hb) ha]

theorem commutes (ha : a ∈ S) (hb : b ∈ S) : b * a = a * b := by
  calc
    _ = b * (d b * a * b) := by rw [h.square ha hb]
    _ = _ := by rw [← mul_assoc,← mul_assoc,← h.normal hb,h.source_left ha hb]

theorem projection (ha : a ∈ S) : (d a * a) * (d a * a) = d a * a := by
  rw [mul_assoc,h.source_right ha ha]

end Laws

section
variable {T X : Type*} [Monoid T] [MulAction T X] {S : Set T} {d : T → T}

/-- The image of every supported map equals the common fixed space
of the projection. A concrete range statement, without a closure. -/
theorem fixed_range (h : Laws S d) {a b : T} (ha : a ∈ S) (hb : b ∈ S) :
    Set.range (fun x : X => a • x) = {x | (d b * b) • x = x} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact show (d b * b) • (a • x) = a • x by rw [← mul_smul,h.source_left ha hb]
  · intro hy
    refine ⟨d a • y,?_⟩
    dsimp only
    rw [← mul_smul, ← h.normal ha, h.common ha hb]
    exact hy

end
end Dynamics.Joint.Support
end

-- Source module Dynamics.JJoinLift
section
/-! # Extending (12) to all pairs of supported operators
A product almost-everywhere equality cannot in general be
specialized to the diagonal. The support argument makes that legal
here, even for atomless laws on the contraction ball. -/
namespace Dynamics.Joint.Support
open MeasureTheory Filter Topology TopologicalSpace
open scoped Classical

variable {M : Type} [MeasurableSpace M] [TopologicalSpace M]
    {μ : Measure M}

def carrier (μ : Measure M) := {x | ∀ U ∈ 𝓝 x, μ U ≠ 0}

theorem conull [SecondCountableTopology M] (μ : Measure M) :
    ∀ᵐ x ∂μ, x ∈ carrier μ := by
  have b : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis M, x ∈ U → μ U ≠ 0 := by
    rw [ae_ball_iff (countable_countableBasis M)]
    intro U _
    by_cases h : μ U = 0
    · have e : ∀ᵐ x ∂μ, x ∉ U := by simpa [ae_iff] using h
      exact e.mono (fun x hx hxu => (hx hxu).elim)
    · exact Eventually.of_forall (fun _ _ => h)
  filter_upwards [b] with x hx
  intro U hU
  obtain ⟨V,hV,hxV,sub⟩ := (isBasis_countableBasis M).mem_nhds_iff.mp hU
  exact fun h => hx V hV hxV (measure_mono_null sub h)

theorem from_product [IsProbabilityMeasure μ] {T : Set (M × M)} (closed : IsClosed T)
    (ae : ∀ᵐ z ∂μ.prod μ, z ∈ T) {x y : M} (hx : x ∈ carrier μ) (hy : y ∈ carrier μ) :
    (x,y) ∈ T := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp (closed.isOpen_compl.mem_nhds hn)
  have zero : (μ.prod μ) (U ×ˢ V) = 0 := measure_mono_null sub (ae_iff.mp ae)
  rw [Measure.prod_prod] at zero
  exact mul_ne_zero (hx U hU) (hy V hV) zero

variable [Semigroup M] [IsProbabilityMeasure μ] {d : M → M}

/-- On a topological semigroup of contractions with an adjoint operation,
(12) for two independent draws gives all the algebraic laws. -/
theorem laws_of_ae [ContinuousMul M] [T2Space M]
    (dc : Continuous d) (inv : Function.Involutive d)
    (symm : MeasurePreserving d μ μ)
    (h : ∀ᵐ z ∂μ.prod μ, d z.2 * z.1 * z.2 = z.1) :
    Laws (carrier μ) d where
  stable := by
    intro x hx U hU zero
    have e : ∀ᵐ z ∂μ, z ∉ U := by simpa [ae_iff] using zero
    have e' := symm.quasiMeasurePreserving.ae e
    apply hx (d ⁻¹' U) (dc.continuousAt hU)
    simpa [ae_iff] using e'
  invol := fun _ => inv _
  square := by
    intro a b ha hb
    have c : IsClosed {z : M × M | d z.2 * z.1 * z.2 = z.1} :=
      isClosed_eq (((dc.comp continuous_snd).mul continuous_fst).mul continuous_snd) continuous_fst
    exact from_product c h ha hb

theorem commute_ae [SecondCountableTopology M] [ContinuousMul M] [T2Space M]
    (dc : Continuous d) (inv : Function.Involutive d)
    (symm : MeasurePreserving d μ μ)
    (h : ∀ᵐ z ∂μ.prod μ, d z.2 * z.1 * z.2 = z.1) :
    ∃ S : Set M, (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ a ∈ S, ∀ b ∈ S,
      a * b = b * a ∧ d a * a = d b * b ∧ d a * a = a * d a := by
  have laws := laws_of_ae dc inv symm h
  exact ⟨carrier μ,conull μ,fun _ ha _ hb =>
    ⟨laws.commutes hb ha,laws.common ha hb,laws.normal ha⟩⟩

end Dynamics.Joint.Support
end
