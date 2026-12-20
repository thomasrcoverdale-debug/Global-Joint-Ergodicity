import Dynamics.SixthTransportFixed
import Dynamics.SixthLatticeSquare

/-! # Decay on the exact selected projected signal -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles Diagonal
open scoped InnerProductSpace
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

variable {d : (B.val.base.L 0).X → ℕ → Bool}
  [Nonempty (B.val.base.L 0).X] {J : Type} [Countable J]
  {P : J → Set (B.val.base.L 1).X} {χ : o.s → J → (B.val.base.L 0).X → ℂ}
  {f : Slots ι → Model U o.R → ℂ}

def SquareReturn (d : (B.val.base.L 0).X → ℕ → Bool)
    (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ)
    (Good : (B.val.base.L 1).X → Prop) : Prop :=
  ∃ w, Good w ∧ GoodGlobal A B w ∧ LocalLines A B d P χ w ∧
    ∃ a : o.s → Model U o.R → ℂ,
      (∀ i, BM (a i)) ∧ tensorValue a (keep o.s (globalPoint A B w)) ≠ 0 ∧
      (∀ i : o.s, i.val = o.i → (μ.map (encode U o.hb))[a i|centerField o] =ᵐ[μ.map (encode U o.hb)] 0) ∧
      (∀ i : o.s, i.val = o.i → ∀ᵐ t ∂(A.bottom B w).map d,
        let κ := cells (B.val.base.L 0).μ d t
        ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
          (fun n y => a i (A.originalZero B (A.timeZero B n y))) N z) atTop (𝓝 0)) ∧
      ∃ (E : Finset J) (v : o.s → J), (∀ j ∈ E, w ∈ P j) ∧
        0 < baseFibre A B w {z | ∀ j ∈ E, z ∈ P j} ∧ (∀ i, v i ∈ E) ∧
        Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
          (fun p => ‖∫ y, ∏ i, lineProjection (cells (B.val.base.L 0).μ d) d (χ i (v i))
            (a i ∘ A.originalZero B) (A.translateZero B p i y) ∂A.bottom B w‖))

theorem Marked.return_square (extn : Nonempty (Map A.raw B.val)) (h : o.Marked o.index f)
    (gen : A.gen = modelTime U o.R o.index)
    (sat : Rich A.layout B) (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {r : Model U o.R → ℕ → Bool} (hr : FactorCode (μ.map (encode U o.hb)) (centerField o) r)
    (hdx : Measurable[MeasurableSpace.comap d inferInstance,MeasurableSpace.comap r inferInstance]
      (A.originalZero B))
    (hP : ∀ j, MeasurableSet (P j)) (bm : ∀ i j, BM (χ i j))
    (ident : ∀ i, ∃ j, P j = Set.univ ∧ χ i j = fun _ => 1)
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂(B.val.base.L 0).μ.map d,
      (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 0)
    (normal : ∀ i j, ∀ᵐ t ∂(B.val.base.L 0).μ.map d,
      (∀ᵐ y ∂cells (B.val.base.L 0).μ d t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 1)
    (named : ∀ᵐ w ∂(B.val.base.L 1).μ, NamedAt (cells (B.val.base.L 0).μ d) (joint B 0)
      (fun i => d ∘ (fun z => slots B 0 z i)) (A.globalLaw B 1) P χ w)
    {Good : (B.val.base.L 1).X → Prop} (good : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w) :
    SquareReturn A B d P χ Good := by
  obtain ⟨w,⟨gw,sq⟩,hw,lines,a,ba,na,ca,ret⟩ := h.return_fixed A B extn sat hd hr hdx
    hP bm ident orth normal named (good.and (A.bottom_square_all B hd))
  refine ⟨w,gw,hw,lines,a,ba,na,ca,?_,ret⟩
  intro i hi
  apply sq _ (ba i)
  rw [gen]
  exact ca i hi
end Obstruction
end Dynamics.JointRotation.Join
