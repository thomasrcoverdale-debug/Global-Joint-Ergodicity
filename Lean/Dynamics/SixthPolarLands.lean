import Dynamics.SixthPolar

/-! # Gram, injectivity and density statements on the common subspaces -/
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

/-- A pair of possibly unrelated Hilbert spaces and an edge into the
first, preserving the two selected subspaces, with injective adjoint
there and known Gram on the target. -/
structure Lands (A : Submodule ℂ U) (B : Submodule ℂ V)
    (F : V →L[ℂ] U) (M : U →L[ℂ] U) : Prop where
  maps : ∀ v ∈ B, F v ∈ A
  detects : ∀ u ∈ A, (F†) u = 0 → u = 0
  gram : ∀ u ∈ A, F ((F†) u) = M u

variable {A : Submodule ℂ U} {B : Submodule ℂ V}
  {M : U →L[ℂ] U} {T : V →L[ℂ] V} {f : V →L[ℂ] U}

variable [CompleteSpace A] [CompleteSpace B]

theorem Lands.result (h : Lands A B f M) (g : Lands B A (f†) T) :
    DenseRange (cut A B f) ∧ Function.Injective (cut A B f) ∧
      (cut A B f)† ∘L cut A B f = cut B B T := by
  refine ⟨dense_of_dual _ ?_,?_,?_⟩
  · intro u hu
    rw [cut_adjoint] at hu
    apply Subtype.ext
    apply h.detects _ u.property
    rw [← cut_val _ _ g.maps,hu]
    rfl
  · intro v w eq
    have e : f v = f w := (cut_val A B h.maps v).symm.trans
      ((congrArg Subtype.val eq).trans (cut_val A B h.maps w))
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply g.detects _ (B.sub_mem v.property w.property)
    rw [adjoint_adjoint,map_sub,e,sub_self]
  · rw [cut_adjoint]
    apply ContinuousLinearMap.ext; intro v
    have e := g.gram v v.property
    rw [adjoint_adjoint] at e
    change B.orthogonalProjection ((f†) (cut A B f v)) = B.orthogonalProjection (T v)
    rw [cut_val A B h.maps,e]

variable {Ω X Y I J : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace Ω] [StandardBorelSpace X]
  [StandardBorelSpace Y] [StandardBorelSpace I] [StandardBorelSpace J]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} {j : Ω → J}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : I → W →L[ℂ] U} {N : J → L →L[ℂ] V}

def Tri {Ω X I J : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSpace J]
    (ρ : Measure Ω) (x : Ω → X) (i : Ω → I) (j : Ω → J) : Prop :=
  ρ.map (fun w => (x w,i w,j w)) = (ρ.map x).prod ((ρ.map i).prod (ρ.map j))


omit [CompleteSpace A] in
theorem lands [SecondCountableTopology U] [SecondCountableTopology W]
    {C : Submodule ℂ W}
    (hx : Measurable x) (hy : Measurable y) (hi : Measurable i) (hj : Measurable j)
    (ind : Tri ρ x i j) (ind' : Tri ρ i x y)
    (rect : ∀ᵐ w ∂ρ, Rect (F (x w)) (G (y w)) (K (i w)) (N (j w)))
    (hA : ∀ u, u ∈ A ↔ active (ρ.map x) F u = u ∧ active (ρ.map i) K u = u)
    (hC : ∀ w ∈ C, active (ρ.map y) G w = w) :
    ∃ M, ∀ᵐ w ∂ρ, Lands A C (K (i w)) M := by
  haveI := isProbabilityMeasure_map (μ := ρ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hi.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hj.aemeasurable
  haveI := isProbabilityMeasure_map (μ := ρ) hy.aemeasurable
  have hf := spans_active (ρ.map x) F
  have hg := spans_active (ρ.map y) G
  have hk := spans_active (ρ.map i) K
  obtain ⟨M,eq,ker⟩ := restricted_gram hx hi hj (front_swap hx hi hj ind) rect hf hk
  have tr := intertwining hi hx hy ind' (rect.mono fun _ h => h.transpose) hf hg
  refine ⟨M,?_⟩
  filter_upwards [ae_of_ae_map hi.aemeasurable eq, ae_of_ae_map hi.aemeasurable ker,
    ae_of_ae_map hi.aemeasurable tr, ae_of_ae_map hi.aemeasurable hk.fixes] with w e k t f
  constructor
  · intro v hv
    refine (hA _).mpr ⟨?_,DFunLike.congr_fun f v⟩
    exact (DFunLike.congr_fun t v).trans (congrArg (K (i w)) (hC v hv))
  · intro u hu hn
    obtain ⟨h₁,h₂⟩ := (hA u).mp hu
    exact h₂.symm.trans ((k u h₁).mp hn)
  · intro u hu
    have E := DFunLike.congr_fun e u
    simp only [comp_apply,((hA u).mp hu).1] at E
    exact E

end Dynamics.JointRotation.Plane.Cut
