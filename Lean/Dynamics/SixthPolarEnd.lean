import Dynamics.SixthPolarStationary

/-! # The grouped operator square supplies an actual diagonal family
Four angular coordinates and the corner share a common Hilbert basis.
The four kernel identities retain the exact data of the edge laws. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
open Cut
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000

variable {Ω B I J C D X Y Z T R : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    [MeasurableSpace R] [StandardBorelSpace X] [StandardBorelSpace Y]
    [StandardBorelSpace Z] [StandardBorelSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → B) (i : B → I) (j : B → J)
    (c : B → C) (d : B → D) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (t : Ω → T)
    (corner : Ω → R)

local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩

def DiagonalSquare : Prop :=
  ∃ (F : Edge I (μ.map x) (μ.map y)) (G : Edge J (μ.map z) (μ.map t))
    (K : Edge C (μ.map x) (μ.map z)) (N : Edge D (μ.map y) (μ.map t)),
    μ.map (fun w => (i (p w),x w,y w)) = μ.map (i ∘ p) ⊗ₘ F.law ∧
    μ.map (fun w => (j (p w),z w,t w)) = μ.map (j ∘ p) ⊗ₘ G.law ∧
    μ.map (fun w => (c (p w),x w,z w)) = μ.map (c ∘ p) ⊗ₘ K.law ∧
    μ.map (fun w => (d (p w),y w,t w)) = μ.map (d ∘ p) ⊗ₘ N.law ∧
    (∀ᵐ b ∂μ.map p, Rect (F.op (i b)) (G.op (j b)) (K.op (c b)) (N.op (d b))) ∧
    let A₁ := Cut.meet (active (μ.map (i ∘ p)) F.op) (active (μ.map (c ∘ p)) K.op)
    let A₂ := Cut.meet (active (μ.map (i ∘ p)) (fun t => (F.op t)†)) (active (μ.map (d ∘ p)) N.op)
    let A₃ := Cut.meet (active (μ.map (j ∘ p)) G.op) (active (μ.map (c ∘ p)) (fun t => (K.op t)†))
    let A₄ := Cut.meet (active (μ.map (j ∘ p)) (fun t => (G.op t)†))
      (active (μ.map (d ∘ p)) (fun t => (N.op t)†))
    Cut.Diagonal A₁ A₂ A₃ A₄ μ (i ∘ p) (j ∘ p) (c ∘ p) (d ∘ p) corner F.op G.op K.op N.op

variable {μ p i j c d x y z t corner} [StandardBorelSpace Ω] [StandardBorelSpace I]
  [StandardBorelSpace J] [StandardBorelSpace C] [StandardBorelSpace D]

theorem OperatorSquare.diagonal (h : OperatorSquare μ p i j c d x y z t)
    (hp : Measurable p) (hi : Measurable i) (hj : Measurable j) (hc : Measurable c)
    (hd : Measurable d) (_hx : Measurable x) (_hy : Measurable y) (_hz : Measurable z)
    (_ht : Measurable t) (hcorner : Measurable corner)
    (outside : OutsideLaw μ (i ∘ p) (j ∘ p) (c ∘ p) (d ∘ p) corner) :
    DiagonalSquare μ p i j c d x y z t corner := by
  letI : MeasurableSpace (Lp ℂ 2 (μ.map x)) := borel _
  letI : BorelSpace (Lp ℂ 2 (μ.map x)) := ⟨rfl⟩
  letI : MeasurableSpace (Lp ℂ 2 (μ.map y)) := borel _
  letI : BorelSpace (Lp ℂ 2 (μ.map y)) := ⟨rfl⟩
  letI : MeasurableSpace (Lp ℂ 2 (μ.map z)) := borel _
  letI : BorelSpace (Lp ℂ 2 (μ.map z)) := ⟨rfl⟩
  obtain ⟨F,G,K,N,hF,hG,hK,hN,rect,_⟩ := h
  refine ⟨F,G,K,N,hF,hG,hK,hN,rect,?_⟩
  intro A₁ A₂ A₃ A₄
  exact Cut.stationary A₁ A₂ A₃ A₄ (F := F.op) (G := G.op) (K := K.op) (N := N.op)
    (hi.comp hp) (hj.comp hp) (hc.comp hp) (hd.comp hp) hcorner outside
    F.measurable G.measurable K.measurable N.measurable
    (ae_of_ae_map hp.aemeasurable rect) mem_meet mem_meet mem_meet mem_meet

end Dynamics.JointRotation.Plane.Shared
