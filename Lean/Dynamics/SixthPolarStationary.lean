import Dynamics.SixthPolarRestricted
import Dynamics.SixthPolarOutside
import Dynamics.AdvanceExactGrouped

/-! # Stationary coordinates on the actual common active spaces

Use a single reference sample for the relative unitaries. All operators
of the resulting commuting family have one common orthonormal basis.
This avoids making any choice of square roots. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
open Stationary Join
open scoped Dynamics.JointRotation.Plane.Strong
variable {U V W L : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable {Ω X Y I J : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace Ω] [StandardBorelSpace X]
  [StandardBorelSpace Y] [StandardBorelSpace I] [StandardBorelSpace J]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} {j : Ω → J}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : I → W →L[ℂ] U} {N : J → L →L[ℂ] V}
variable (A : Submodule ℂ U) (B : Submodule ℂ V) (C : Submodule ℂ W) (D : Submodule ℂ L)
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [SecondCountableTopology U] [SecondCountableTopology V]
  [SecondCountableTopology W] [SecondCountableTopology L]


variable {R : Type} [MeasurableSpace R] {z : Ω → R}
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace W] [BorelSpace W]

local instance (S : Submodule ℂ U) : SecondCountableTopology S :=
  TopologicalSpace.Subtype.secondCountableTopology (S : Set U)

/-- Each edge acts by a unitary coordinate times a fixed operator.
The same coefficients describe the corner and both directions. -/
def Diagonal (ρ : Measure Ω) (x : Ω → X) (y : Ω → Y) (i : Ω → I) (j : Ω → J)
    (z : Ω → R) (F : X → V →L[ℂ] U) (G : Y → L →L[ℂ] W)
    (K : I → W →L[ℂ] U) (N : J → L →L[ℂ] V) : Prop :=
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  ∃ (H : Family ρ x y i j z (Strong.U A)) (T : Type) (e : HilbertBasis T ℂ A)
    (ω₀ : Ω) (a c b : Strong.U A),
    (∀ k t, ∃ r : ℂ, ‖r‖ = 1 ∧ H.op k (e t) = r • e t) ∧
    ∀ᵐ ω ∂ρ,
      (∀ v, H.op (H.a (x ω)) (a (cut A B (F (x ω₀)) v)) = cut A B (F (x ω)) v) ∧
      (∀ l, H.op (H.b (y ω)) (b (cut A C (K (i ω₀)) (cut C D (G (y ω₀)) l))) =
        c (cut A C (K (i ω₀)) (cut C D (G (y ω)) l))) ∧
      (∀ w, H.op (H.c (i ω)) (c (cut A C (K (i ω₀)) w)) = cut A C (K (i ω)) w) ∧
      (∀ l, H.op (H.e (j ω)) (b (cut A B (F (x ω₀)) (cut B D (N (j ω₀)) l))) =
        a (cut A B (F (x ω₀)) (cut B D (N (j ω)) l)))

set_option maxHeartbeats 2200000 in
theorem stationary
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (hz : Measurable z) (law : OutsideLaw ρ x y i j z)
    (mf : ∀ v, Measurable fun a => F a v) (mg : ∀ l, Measurable fun a => G a l)
    (mk : ∀ w, Measurable fun a => K a w) (mn : ∀ l, Measurable fun a => N a l)
    (rect : ∀ᵐ w ∂ρ, Rect (F (x w)) (G (y w)) (K (i w)) (N (j w)))
    (hA : ∀ u, u ∈ A ↔ active (ρ.map x) F u = u ∧ active (ρ.map i) K u = u)
    (hB : ∀ v, v ∈ B ↔ active (ρ.map x) (fun t => (F t)†) v = v ∧ active (ρ.map j) N v = v)
    (hC : ∀ w, w ∈ C ↔ active (ρ.map y) G w = w ∧ active (ρ.map i) (fun t => (K t)†) w = w)
    (hD : ∀ l, l ∈ D ↔ active (ρ.map y) (fun t => (G t)†) l = l ∧
      active (ρ.map j) (fun t => (N t)†) l = l) :
    Diagonal A B C D ρ x y i j z F G K N := by
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  haveI : Nonempty Ω := ⟨(ae_of_all ρ fun _ => trivial).exists.choose⟩
  obtain ⟨xi,yi⟩ := law.triples hx hy hi hj hz
  obtain ⟨ix,jx⟩ := (law.switch hx hy hi hj hz).triples hi hj hx hy hz
  obtain ⟨M₁,M₂,M₃,M₄,cutrect⟩ := restricted A B C D hx hy hi hj xi yi ix jx rect hA hB hC hD
  obtain ⟨H,w,a,c,b,eq⟩ := from_rectangle (F := fun t => cut A B (F t))
    (G := fun t => cut C D (G t)) (K := fun t => cut A C (K t))
    (N := fun t => cut B D (N t)) (B := M₁) (S := M₂) (T := M₃) (Z := M₄)
    (cells.graph hz) hz hx hy hi hj law.xy law.ij (law.fibres hx hy hi hj hz)
    (cut_measurable A B mf) (cut_measurable C D mg)
    (cut_measurable A C mk) (cut_measurable B D mn) cutrect
  obtain ⟨T,e,d⟩ := diagonalize_stationary H.op H.inner_op H.commute_op H.V
    H.measurable_V H.stationary_op
  exact ⟨H,T,e,w,a,c,b,d,eq⟩

end Dynamics.JointRotation.Plane.Cut
