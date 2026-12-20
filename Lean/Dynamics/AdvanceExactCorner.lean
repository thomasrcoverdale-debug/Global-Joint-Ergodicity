import Dynamics.AdvanceExactSquare

/-!
# Restrict the four edges to common active subspaces

Orthogonal compression preserves rectangle identities on reducing
corners. A restricted kernel calculation at either endpoint gives
injectivity or dense range of the compressed edge.
-/

open ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {U V W L : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

variable (A : Submodule ℂ U) (B : Submodule ℂ V)
  [CompleteSpace A] [CompleteSpace B]

def edgeCorner (F : V →L[ℂ] U) : B →L[ℂ] A :=
  A.orthogonalProjection ∘L F ∘L B.subtypeL

theorem corner_adjoint (F : V →L[ℂ] U) :
    (edgeCorner A B F)† = edgeCorner B A (F†) := by
  simp only [edgeCorner,adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjection,comp_assoc]

variable {A B} {F : V →L[ℂ] U}

omit [CompleteSpace V] [CompleteSpace B] [CompleteSpace U] in
theorem corner_apply (map : ∀ v : B, F v ∈ A) (v : B) :
    (edgeCorner A B F v : U) = F v :=
  congrArg (fun a : A => (a : U)) (Submodule.orthogonalProjection_mem_subspace_eq_self
    (⟨F v,map v⟩ : A))

omit [CompleteSpace V] [CompleteSpace B] [CompleteSpace U] in
theorem corner_injective (map : ∀ v : B, F v ∈ A) (ker : ∀ v : B, F v = 0 → (v : V) = 0) :
    Function.Injective (edgeCorner A B F) := by
  intro x y e
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply ker
  rw [← corner_apply map,map_sub,e,sub_self]
  rfl

theorem corner_dense (map : ∀ u : A, (F†) u ∈ B)
    (ker : ∀ u : A, (F†) u = 0 → (u : U) = 0) :
    DenseRange (edgeCorner A B F) := by
  let T := edgeCorner A B F
  have inj : Function.Injective (T†) := by
    unfold T
    rw [corner_adjoint]
    exact corner_injective map ker
  have h : (LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro u hu
    apply inj
    rw [map_zero]
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [adjoint_inner_right]
    exact hu _ ⟨_,rfl⟩
  intro u
  change u ∈ (LinearMap.range T.toLinearMap).topologicalClosure
  rw [h]
  trivial

theorem corner_gram (map : ∀ v : B, F v ∈ A) {S : V →L[ℂ] V}
    (eq : ∀ v : B, (F†) (F v) = S v) :
    (edgeCorner A B F)† ∘L edgeCorner A B F = edgeCorner B B S := by
  rw [corner_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  change B.orthogonalProjection ((F†) (edgeCorner A B F v)) = B.orthogonalProjection (S v)
  rw [corner_apply map,eq]

variable {C : Submodule ℂ W} {D : Submodule ℂ L} [CompleteSpace C] [CompleteSpace D]
  {G : L →L[ℂ] W} {K : W →L[ℂ] U} {N : L →L[ℂ] V}

theorem Rect.corner (h : Rect F G K N)
    (n : ∀ l : D, N l ∈ B) (g : ∀ l : D, G l ∈ C)
    (k : ∀ w : C, K w ∈ A) (g' : ∀ w : C, (G†) w ∈ D) :
    Rect (edgeCorner A B F) (edgeCorner C D G) (edgeCorner A C K) (edgeCorner B D N) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro l
    change A.orthogonalProjection (F (edgeCorner B D N l)) =
      A.orthogonalProjection (K (edgeCorner C D G l))
    rw [corner_apply n,corner_apply g]
    exact congrArg A.orthogonalProjection (DFunLike.congr_fun h.cross (l : L))
  · rw [corner_adjoint,corner_adjoint]
    apply ContinuousLinearMap.ext
    intro w
    change B.orthogonalProjection ((F†) (edgeCorner A C K w)) =
      B.orthogonalProjection (N (edgeCorner D C (G†) w))
    rw [corner_apply k,corner_apply g']
    exact congrArg B.orthogonalProjection (DFunLike.congr_fun h.rev (w : W))


/-- The common range of two orthogonal projections, expressed as
their joint fixed subspace. -/
def commonFixed (P Q : U →L[ℂ] U) : Submodule ℂ U where
  carrier := {u | P u = u ∧ Q u = u}
  zero_mem' := ⟨map_zero P,map_zero Q⟩
  add_mem' := by
    rintro u v ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by rw [map_add,a,c],by rw [map_add,b,d]⟩
  smul_mem' := by
    rintro c u ⟨a,b⟩
    exact ⟨by rw [map_smul,a],by rw [map_smul,b]⟩

instance commonFixed_complete (P Q : U →L[ℂ] U) : CompleteSpace (commonFixed P Q) := by
  have h : IsClosed (commonFixed P Q : Set U) :=
    (isClosed_eq P.continuous continuous_id).inter (isClosed_eq Q.continuous continuous_id)
  exact h.completeSpace_coe

variable {P Q : U →L[ℂ] U} {S R : V →L[ℂ] V}

omit [CompleteSpace U] [CompleteSpace V] in
theorem commonFixed_map (fix : P ∘L F = F) (link : Q ∘L F = F ∘L R)
    (v : commonFixed S R) : F v ∈ commonFixed P Q := by
  have e : R v = v := v.property.2
  exact ⟨DFunLike.congr_fun fix (v : V),(DFunLike.congr_fun link (v : V)).trans (congrArg F e)⟩

theorem corner_of_fixed (fix : P ∘L F = F) (back : S ∘L F† = F†)
    (link : Q ∘L F = F ∘L R) (symQ : Q† = Q) (symR : R† = R)
    (zero : ∀ v, R v = v → (F v = 0 ↔ S v = 0))
    (zerob : ∀ u, Q u = u → ((F†) u = 0 ↔ P u = 0))
    {T : V →L[ℂ] V} (gram : (F† ∘L F) ∘L R = T) :
    let G := edgeCorner (commonFixed P Q) (commonFixed S R) F
    DenseRange G ∧ Function.Injective G ∧ G† ∘L G =
      edgeCorner (commonFixed S R) (commonFixed S R) T := by
  have rev := congrArg adjoint link.symm
  rw [adjoint_comp,adjoint_comp,symR,symQ] at rev
  have f := commonFixed_map (S := S) fix link
  have b := commonFixed_map (S := P) back rev
  refine ⟨corner_dense b ?_,corner_injective f ?_,corner_gram f ?_⟩
  · intro u hu
    exact u.property.1.symm.trans ((zerob _ u.property.2).mp hu)
  · intro v hv
    exact v.property.1.symm.trans ((zero _ v.property.2).mp hv)
  · intro v
    have e : R v = v := v.property.2
    rw [← gram,comp_apply,e,comp_apply]

end Dynamics.JointRotation.Plane
