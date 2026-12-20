import Dynamics.PlaneLaw
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Operator identities of a grouped conditional square. All four cell
Hilbert spaces may differ, including on nonergodic fibres. -/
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

structure Rect (F : V →L[ℂ] U) (G : L →L[ℂ] W)
    (K : W →L[ℂ] U) (N : L →L[ℂ] V) : Prop where
  cross : F ∘L N = K ∘L G
  rev : F† ∘L K = N ∘L G†

variable {F : V →L[ℂ] U} {G : L →L[ℂ] W} {K : W →L[ℂ] U} {N : L →L[ℂ] V}

/-- Testing the same two conditional correlations in the two orders
of exposure gives (A.1). -/
theorem rect_of_tests
    (one : ∀ u l, ⟪u, K (G l)⟫ = ⟪(F†) u, N l⟫)
    (two : ∀ v w, ⟪v, N ((G†) w)⟫ = ⟪F v, K w⟫) : Rect F G K N := by
  constructor
  · ext l
    refine ext_inner_left ℂ fun u => ?_
    simpa only [comp_apply,adjoint_inner_left] using (one u l).symm
  · ext w
    refine ext_inner_left ℂ fun v => ?_
    simpa only [comp_apply,adjoint_inner_right] using (two v w).symm

theorem Rect.flip (h : Rect F G K N) : Rect (F†) (G†) N K :=
  ⟨h.rev,by rw [adjoint_adjoint,adjoint_adjoint,h.cross]⟩

theorem Rect.transpose (h : Rect F G K N) : Rect K N F G := by
  refine ⟨h.cross.symm,?_⟩
  simpa only [adjoint_comp, adjoint_adjoint] using congrArg adjoint h.rev

theorem Rect.swap (h : Rect F G K N) : Rect G F (K†) (N†) := h.transpose.flip.transpose

/-- The variable on the opposite edge disappears from each Gram relation. -/
theorem Rect.gram (h : Rect F G K N) :
    (K ∘L K†) ∘L F = F ∘L (N ∘L N†) := by
  rw [comp_assoc,h.transpose.rev,← comp_assoc,← h.cross,comp_assoc]

theorem Rect.grams (h : Rect F G K N) :
    (K ∘L K†) ∘L F = F ∘L (N ∘L N†) ∧
    (K† ∘L K) ∘L G = G ∘L (N† ∘L N) ∧
    (F† ∘L F) ∘L N = N ∘L (G† ∘L G) ∧
    (F ∘L F†) ∘L K = K ∘L (G ∘L G†) := by
  refine ⟨h.gram,?_,?_,h.transpose.gram⟩
  · simpa only [adjoint_adjoint] using h.swap.gram
  · simpa only [adjoint_adjoint] using h.flip.transpose.gram

end Dynamics.JointRotation.Plane
