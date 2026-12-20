import Dynamics.FifthSquareEdges

/-! # Restricting the grouped square to the common active spaces

All compressions are defined everywhere, including the exceptional
sets of argument values. On good samples they act by the uncompressed
maps. Restriction does not require inverses of any Gram operators. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
variable {U V W L : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

def meet (P Q : U →L[ℂ] U) : Submodule ℂ U :=
  LinearMap.ker (P - ContinuousLinearMap.id ℂ U).toLinearMap ⊓
    LinearMap.ker (Q - ContinuousLinearMap.id ℂ U).toLinearMap

omit [CompleteSpace U] in
theorem mem_meet {P Q : U →L[ℂ] U} (v : U) :
    v ∈ meet P Q ↔ P v = v ∧ Q v = v := by
  change (P v - v = 0 ∧ Q v - v = 0) ↔ _
  simp only [sub_eq_zero]

instance (P Q : U →L[ℂ] U) : CompleteSpace (meet P Q) := by
  have cl : IsClosed {v : U | P v = v ∧ Q v = v} :=
    (isClosed_eq P.continuous continuous_id).inter (isClosed_eq Q.continuous continuous_id)
  have e : (↑(meet P Q) : Set U) = {v | P v = v ∧ Q v = v} := Set.ext mem_meet
  rw [← e] at cl
  exact cl.completeSpace_coe

variable (A : Submodule ℂ U) (B : Submodule ℂ V) (C : Submodule ℂ W) (D : Submodule ℂ L)
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]

/-- Compression from the chosen source to the chosen target. -/
def cut (F : V →L[ℂ] U) : B →L[ℂ] A :=
  A.orthogonalProjection ∘L F ∘L B.subtypeL

omit [CompleteSpace U] [CompleteSpace V] [CompleteSpace B] in
theorem cut_val {F : V →L[ℂ] U} (h : ∀ v ∈ B, F v ∈ A) (v : B) :
    (cut A B F v : U) = F v := by
  change ↑(A.orthogonalProjection (F v)) = F v
  exact congrArg Subtype.val (A.orthogonalProjection_mem_subspace_eq_self ⟨F v,h v v.property⟩)

theorem cut_adjoint (F : V →L[ℂ] U) : (cut A B F)† = cut B A (F†) := by
  simp only [cut,adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjection,comp_assoc]

omit [CompleteSpace U] [CompleteSpace V] [CompleteSpace B] in
theorem cut_measurable {X : Type} [MeasurableSpace X] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace A] [BorelSpace A] {F : X → V →L[ℂ] U} (h : ∀ v, Measurable fun i => F i v)
    (v : B) : Measurable fun i => cut A B (F i) v :=
  A.orthogonalProjection.continuous.measurable.comp (h v)

theorem dense_of_dual (F : V →L[ℂ] U) (h : ∀ u, (F†) u = 0 → u = 0) : DenseRange F := by
  have t : (LinearMap.range F.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro u hu
    apply h
    apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right,adjoint_inner_right]
    exact hu (F v) ⟨v,rfl⟩
  intro u
  change u ∈ (LinearMap.range F.toLinearMap).topologicalClosure
  rw [t]
  trivial

theorem cut_rect {F : V →L[ℂ] U} {G : L →L[ℂ] W} {K : W →L[ℂ] U} {N : L →L[ℂ] V}
    (rect : Rect F G K N) (fg : ∀ l ∈ D, G l ∈ C) (fk : ∀ w ∈ C, K w ∈ A)
    (fn : ∀ l ∈ D, N l ∈ B) (fr : ∀ w ∈ C, (G†) w ∈ D) :
    Rect (cut A B F) (cut C D G) (cut A C K) (cut B D N) := by
  constructor
  · apply ContinuousLinearMap.ext; intro l
    have e : F (N l) = K (G l) := DFunLike.congr_fun rect.cross (l : L)
    change A.orthogonalProjection (F (cut B D N l)) =
      A.orthogonalProjection (K (cut C D G l))
    rw [cut_val B D fn,cut_val C D fg,e]
  · rw [cut_adjoint,cut_adjoint]
    apply ContinuousLinearMap.ext; intro w
    have e : (F†) (K w) = N ((G†) w) := DFunLike.congr_fun rect.rev (w : W)
    change B.orthogonalProjection ((F†) (cut A C K w)) =
      B.orthogonalProjection (N (cut D C (G†) w))
    rw [cut_val A C fk,cut_val D C fr,e]

end Dynamics.JointRotation.Plane.Cut
