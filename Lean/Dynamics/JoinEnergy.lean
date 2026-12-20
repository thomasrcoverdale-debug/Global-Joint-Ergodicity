import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-! Equation (10). Energies use the actual L² conditional expectation.
Only inclusion of the old conditioning field under pullback is needed. -/

open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation

/-- One level equipped with one of its conditioning fields. -/
structure Level where
  X : Type
  [m : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  H : MeasurableSpace X
  sub : H ≤ m

attribute [instance] Level.m Level.prob

abbrev Space (A : Level) := Lp ℂ 2 A.μ

def proj (A : Level) : Space A →L[ℂ] Space A :=
  (lpMeas ℂ ℂ A.H 2 A.μ).subtypeL.comp (condExpL2 ℂ ℂ A.sub)

def energy {A : Level} (x : Space A) := ‖proj A x‖ ^ 2

theorem proj_meas (A : Level) (x : Space A) :
    AEStronglyMeasurable[A.H] (proj A x) A.μ :=
  aestronglyMeasurable_condExpL2 A.sub x

theorem proj_inner (A : Level) (x y : Space A)
    (hy : AEStronglyMeasurable[A.H] y A.μ) :
    ⟪proj A x, y⟫_ℂ = ⟪x,y⟫_ℂ :=
  inner_condExpL2_eq_inner_fun A.sub x y hy

theorem energy_le {A : Level} (x : Space A) : energy x ≤ ‖x‖ ^ 2 := by
  have hh : ‖proj A x‖ ≤ ‖x‖ := norm_condExpL2_coe_le A.sub x
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

/-- A projection of the underlying spaces pulls tests in the other
direction. Its conditioning field may strictly increase. -/
structure Link (A B : Level) where
  map : B.X → A.X
  preserve : MeasurePreserving map B.μ A.μ
  field : Measurable[B.H,A.H] map

variable {A B C : Level}

def Link.pull (e : Link A B) : Space A →ₗᵢ[ℂ] Space B :=
  Lp.compMeasurePreservingₗᵢ ℂ e.map e.preserve

theorem Link.coe (e : Link A B) (x : Space A) : e.pull x =ᵐ[B.μ] x ∘ e.map :=
  Lp.coeFn_compMeasurePreserving x e.preserve

theorem Link.sub (e : Link A B) (x : Space A) :
    AEStronglyMeasurable[B.H] (e.pull (proj A x)) B.μ := by
  obtain ⟨g,hm,he⟩ := proj_meas A x
  refine ⟨g ∘ e.map,hm.comp_measurable e.field,(e.coe _).trans ?_⟩
  exact e.preserve.quasiMeasurePreserving.ae_eq he

theorem Link.gain (e : Link A B) (x : Space A) :
    ‖proj B (e.pull x) - e.pull (proj A x)‖ ^ 2 =
      energy (e.pull x) - energy x := by
  rw [norm_sub_sq (𝕜 := ℂ),proj_inner _ _ _ (e.sub x),e.pull.inner_map_map,
    ← proj_inner A x _ (proj_meas A x),inner_self_eq_norm_sq,e.pull.norm_map]
  unfold energy
  ring

theorem Link.mono (e : Link A B) (x : Space A) : energy x ≤ energy (e.pull x) :=
  sub_nonneg.mp ((sq_nonneg _).trans_eq (e.gain x))

theorem Link.rigid (e : Link A B) {x : Space A} (h : energy (e.pull x) ≤ energy x) :
    proj B (e.pull x) = e.pull (proj A x) := by
  have eq := le_antisymm h (e.mono x)
  have sq := e.gain x
  rw [eq,sub_self] at sq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))

end Dynamics.JointRotation.Join.Saturation
