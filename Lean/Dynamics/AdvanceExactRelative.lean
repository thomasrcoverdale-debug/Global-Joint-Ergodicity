import Dynamics.PlaneRect
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-!
# Relative unitary coordinates for the grouped square

Instead of taking a square root on each edge, use a single reference
rectangle. Edges with the same source Gram operator differ by a unique
unitary on the target. Transport the bottom two edges to that target by
composing with the corresponding reference edges. This yields the
unitary square directly, without unbounded inverse operators.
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

omit [CompleteSpace V] in
/-- Equal norm maps with dense ranges have a relative unitary. -/
theorem relative_unitary {B F : V →L[ℂ] U} (hb : DenseRange B) (hi : Function.Injective B)
    (hf : DenseRange F) (eq : ∀ x, ‖F x‖ = ‖B x‖) :
    ∃ T : U ≃ₗᵢ[ℂ] U, ∀ x, T (B x) = F x := by
  let R := LinearMap.range B.toLinearMap
  let e : V ≃ₗ[ℂ] R := LinearEquiv.ofInjective B.toLinearMap hi
  let A := F.toLinearMap.comp e.symm.toLinearMap
  have normA (y : R) : ‖A y‖ = ‖y‖ := by
    obtain ⟨x,rfl⟩ := e.surjective y
    change ‖F (e.symm (e x))‖ = ‖B x‖
    rw [LinearEquiv.symm_apply_apply,eq]
  let S : R →ₗᵢ[ℂ] U := ⟨A,normA⟩
  have dense : DenseRange R.subtypeL := by
    intro x
    exact closure_mono (show Set.range B ⊆ Set.range R.subtypeL from by
      rintro _ ⟨y,rfl⟩
      exact ⟨e y,rfl⟩) (hb x)
  have ind : IsUniformInducing R.subtypeL := R.subtypeₗᵢ.isometry.isUniformInducing
  let T := S.toContinuousLinearMap.extend R.subtypeL dense ind
  have te (x) : T (B x) = F x := by
    change T (R.subtypeL (e x)) = F x
    rw [show T (R.subtypeL (e x)) = S (e x) from extend_eq _ _ _ _ (e x)]
    change F (e.symm (e x)) = F x
    rw [LinearEquiv.symm_apply_apply]
  have nt : ∀ x, ‖T x‖ = ‖x‖ := by
    intro x
    exact hb.induction_on x (isClosed_eq T.continuous.norm continuous_norm)
      (fun y => (congrArg norm (te y)).trans (eq y))
  let P : U →ₗᵢ[ℂ] U := ⟨T.toLinearMap,nt⟩
  have sur : Function.Surjective P := by
    intro x
    change x ∈ Set.range P
    apply closure_minimal _ P.isometry.isClosedEmbedding.isClosed_range (hf x)
    rintro _ ⟨y,rfl⟩
    exact ⟨B y,te y⟩
  exact ⟨LinearIsometryEquiv.ofSurjective P sur,te⟩

theorem gram_norm {B F : V →L[ℂ] U} (h : F† ∘L F = B† ∘L B) (x) :
    ‖F x‖ = ‖B x‖ := by
  have e : (F†) (F x) = (B†) (B x) := DFunLike.congr_fun h x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← adjoint_inner_right,e,adjoint_inner_right]

variable {F F₀ : V →L[ℂ] U} {G G₀ : L →L[ℂ] W} {K K₀ : W →L[ℂ] U} {N N₀ : L →L[ℂ] V}

/-- The source Gram of a two-edge path is determined by the source
Grams of the two edges ending at its initial cell. -/
theorem Rect.path_gram (h : Rect F G K N) :
    (F ∘L N)† ∘L (F ∘L N) = (N† ∘L N) ∘L (G† ∘L G) := by
  rw [adjoint_comp,comp_assoc,← comp_assoc (F†),h.grams.2.2.1,← comp_assoc]

set_option maxHeartbeats 600000 in
theorem Rect.relative_square (h₀ : Rect F₀ G₀ K₀ N₀) (h : Rect F G K N)
    (dF : DenseRange F₀) (dK : DenseRange K₀) (dN : DenseRange N₀)
    (iF : Function.Injective F₀) (iK : Function.Injective K₀)
    (iN : Function.Injective N₀)
    (f : DenseRange F) (g : DenseRange G) (k : DenseRange K) (n : DenseRange N)
    (fg : F† ∘L F = F₀† ∘L F₀) (gg : G† ∘L G = G₀† ∘L G₀)
    (kg : K† ∘L K = K₀† ∘L K₀) (ng : N† ∘L N = N₀† ∘L N₀) :
    ∃ A B C E : U ≃ₗᵢ[ℂ] U, (∀ x, A (F₀ x) = F x) ∧
      (∀ y, B (K₀ (G₀ y)) = K₀ (G y)) ∧ (∀ v, C (K₀ v) = K v) ∧
      (∀ y, E (F₀ (N₀ y)) = F₀ (N y)) ∧ (∀ u, A (E u) = C (B u)) := by
  have path : (F ∘L N)† ∘L (F ∘L N) = (F₀ ∘L N₀)† ∘L (F₀ ∘L N₀) := by
    rw [h.path_gram,h₀.path_gram,ng,gg]
  have p (x) : ‖F₀ (N x)‖ = ‖F₀ (N₀ x)‖ :=
    (gram_norm fg (N x)).symm.trans (gram_norm path x)
  have q (x) : ‖K₀ (G x)‖ = ‖F₀ (N₀ x)‖ := by
    rw [← gram_norm kg (G x)]
    exact (congrArg norm (DFunLike.congr_fun h.cross.symm x)).trans (gram_norm path x)
  have d : DenseRange (F₀ ∘L N₀) := dF.comp dN F₀.continuous
  have inj : Function.Injective (F₀ ∘L N₀) := iF.comp iN
  obtain ⟨A,a⟩ := relative_unitary dF iF f (gram_norm fg)
  obtain ⟨C,c⟩ := relative_unitary dK iK k (gram_norm kg)
  obtain ⟨B,b⟩ := relative_unitary (F := K₀ ∘L G) d inj (dK.comp g K₀.continuous) q
  obtain ⟨E,e⟩ := relative_unitary (F := F₀ ∘L N) d inj (dF.comp n F₀.continuous) p
  refine ⟨A,B,C,E,a,?_,c,e,?_⟩
  · rw [h₀.cross] at b
    exact b
  · intro u
    refine d.induction_on u (isClosed_eq (A.continuous.comp E.continuous)
      (C.continuous.comp B.continuous)) ?_
    intro y
    rw [e,b,comp_apply,comp_apply,a,c]
    exact DFunLike.congr_fun h.cross y

end Dynamics.JointRotation.Plane
