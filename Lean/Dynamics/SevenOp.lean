import Dynamics.JJoinLift
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Removing exceptional pairs of transition operators

A fixed pair of test vectors sees the second transition only through
two vectors in a separable Hilbert space. Densifying their pairs gives
a rectangle of full measure for (12). The original indexing space and
the map to operators need no topological regularity. -/
open MeasureTheory Filter ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct
noncomputable section
namespace Dynamics.Joint.Support

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SecondCountableTopology H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem dense_rectangle {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    {f : X → Y} {p : X → Y → Prop} (cl : ∀ y, IsClosed {z | p y z})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, p y (f x)) :
    ∀ᵐ y ∂μ, ∀ x, (∀ᵐ y' ∂μ, p y' (f x)) → p y (f x) := by
  let S := {z | ∀ᵐ y ∂μ, p y z}
  haveI : Nonempty S := by
    obtain ⟨x,hx⟩ := h.exists
    exact ⟨⟨f x,hx⟩⟩
  filter_upwards [ae_all_iff.mpr fun n => (denseSeq S n).property] with y hy x hx
  have hz := closure_minimal (s := Set.range (denseSeq S)) (t := Subtype.val ⁻¹' {z | p y z})
    (by rintro _ ⟨n,rfl⟩; exact hy n)
    ((cl y).preimage continuous_subtype_val) (denseRange_denseSeq S ⟨f x,hx⟩)
  exact hz

/-- The equation for arbitrary independent draws, tested one scalar at
a time. Indices can represent ordered pairs of positions. -/
def SquareTests {I : Type} (μ : Measure X) (A : I → X → H →L[ℂ] H) : Prop :=
  ∀ i j x y, ∀ᵐ s ∂μ, ∀ᵐ t ∂μ,
    ⟪A i t (A j s x),A j s y⟫_ℂ = ⟪A i t x,y⟫_ℂ

theorem square_rectangle {A B : X → H →L[ℂ] H}
    (h : ∀ x y, ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, ⟪A t (B s x),B s y⟫_ℂ = ⟪A t x,y⟫_ℂ) :
    ∃ S T : Set X, (∀ᵐ s ∂μ, s ∈ S) ∧ (∀ᵐ t ∂μ, t ∈ T) ∧
      ∀ s ∈ S, ∀ t ∈ T, (B s)† * A t * B s = A t := by
  let d := denseSeq H
  let P (n m : ℕ) t (z : H × H) := ⟪A t z.1,z.2⟫_ℂ = ⟪A t (d n),d m⟫_ℂ
  let F (n m : ℕ) s := (B s (d n), B s (d m))
  let S := {s | ∀ n m, ∀ᵐ t ∂μ, P n m t (F n m s)}
  let T := {t | ∀ n m s, (∀ᵐ t' ∂μ, P n m t' (F n m s)) → P n m t (F n m s)}
  have cl (n m : ℕ) (t : X) : IsClosed {z | P n m t z} := by
    exact isClosed_eq (((A t).continuous.comp continuous_fst).inner continuous_snd) continuous_const
  refine ⟨S,T,ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => h (d n) (d m),
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun m =>
      dense_rectangle (f := F n m) (cl n m) (h (d n) (d m)),?_⟩
  intro s hs t ht
  let C := (B s)† * A t * B s
  have eq (n m) : ⟪C (d n),d m⟫_ℂ = ⟪A t (d n),d m⟫_ℂ := by
    change ⟪((B s)†) (A t (B s (d n))),d m⟫_ℂ = _
    rw [adjoint_inner_left]
    exact ht n m s (hs n m)
  have ex (n) : C (d n) = A t (d n) := by
    have e : (fun v => ⟪C (d n),v⟫_ℂ) = fun v => ⟪A t (d n),v⟫_ℂ :=
      (denseRange_denseSeq H).equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) (funext (eq n))
    exact ext_inner_right ℂ (congrFun e)
  exact DFunLike.coe_injective
    ((denseRange_denseSeq H).equalizer C.continuous (A t).continuous (funext ex))

variable {I : Type} [Countable I] {A : I → X → H →L[ℂ] H}

/-- Reversal of the pair gives the adjoint for the same parameter.
The resulting set is closed under adjoints and satisfies the square
identity everywhere on its Cartesian square, including its diagonal. -/
theorem square_laws (h : SquareTests μ A) (rev : I → I)
    (symm : ∀ᵐ t ∂μ, ∀ i, (A i t)† = A (rev i) t) :
    ∃ S : Set (H →L[ℂ] H), Laws S adjoint ∧ ∀ᵐ t ∂μ, ∀ i, A i t ∈ S := by
  choose F G hf hg rect using fun i j =>
    square_rectangle (A := A i) (B := A j) (h i j)
  let E := {s | (∀ i, (A i s)† = A (rev i) s) ∧
    ∀ i j, s ∈ F i j ∧ s ∈ G i j}
  have full : ∀ᵐ s ∂μ, s ∈ E :=
    symm.and (ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun j => (hf i j).and (hg i j))
  let S := {a : H →L[ℂ] H | ∃ t ∈ E, ∃ i, A i t = a}
  refine ⟨S,⟨?_,fun {a} _ => adjoint_adjoint a,?_⟩,full.mono fun s hs i => ⟨s,hs,i,rfl⟩⟩
  · rintro _ ⟨t,ht,i,rfl⟩
    exact ⟨t,ht,rev i,(ht.1 i).symm⟩
  · rintro _ _ ⟨t,ht,i,rfl⟩ ⟨s,hs,j,rfl⟩
    exact rect i j s (hs.2 i j).1 t (ht.2 i j).2

end Dynamics.Joint.Support
