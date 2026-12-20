import Dynamics.SixthLatticeConditional
import Dynamics.SixthTransportProjected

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
open Finset Diagonal Saturation.Inverse.Relative
open scoped InnerProductSpace
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
variable [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}
  {f : Slots ι → Model U o.R → ℂ}
  {J : Type} [Countable J]

def centerField (o : Failure μ U ρ moving) :=
  distalField (μ.map (encode U o.hb)) (modelTime U o.R o.i)

structure LocalLines (d : (B.val.base.L 0).X → ℕ → Bool)
    (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ)
    (w : (B.val.base.L 1).X) : Prop where
  response : FibreResponse (A.globalLaw B 1 w) (joint B 0)
    (fun i => d ∘ (fun z => slots B 0 z i)) (cells (B.val.base.L 0).μ d)
    (A.originalZero B) χ P w
  orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂(A.bottom B w).map d,
    (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 0
  normal : ∀ i j, w ∈ P j → ∀ᵐ t ∂(A.bottom B w).map d,
    (∀ᵐ y ∂cells (B.val.base.L 0).μ d t, χ i j y = 0) ∨
    (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 1
  identity : ∀ i : o.s, i.val = Sum.inl o.i → ∃ j, w ∈ P j ∧ χ i j = fun _ => 1

theorem projected_single (extn : Nonempty (Map A.raw B.val)) (hf₀ : ∀ i, BM (f i))
    (hn : (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0)
    (centered : (μ.map (encode U o.hb))[f (.inl o.i)|centerField o] =ᵐ[μ.map (encode U o.hb)] 0)
    (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {r : Model U o.R → ℕ → Bool} (hr : FactorCode (μ.map (encode U o.hb)) (centerField o) r)
    (hdx : Measurable[MeasurableSpace.comap d inferInstance,MeasurableSpace.comap r inferInstance]
      (A.originalZero B))
    {P : J → Set (B.val.base.L 1).X} (hP : ∀ j, MeasurableSet (P j))
    {χ : o.s → J → (B.val.base.L 0).X → ℂ} (hχ : ∀ i j, BM (χ i j))
    (hlines : ∀ᵐ w ∂(B.val.base.L 1).μ, LocalLines A B d P χ w) :
    ∃ w, GoodGlobal A B w ∧ ∃ a : o.s → Model U o.R → ℂ,
      (∀ i, BM (a i)) ∧ tensorValue a (keep o.s (globalPoint A B w)) ≠ 0 ∧
      (∀ i : o.s, i.val = Sum.inl o.i → (μ.map (encode U o.hb))[a i|centerField o] =ᵐ[μ.map (encode U o.hb)] 0) ∧
      ∃ (E : Finset J) (v : o.s → J), (∀ j ∈ E, w ∈ P j) ∧
        0 < baseFibre A B w {z | ∀ j ∈ E, z ∈ P j} ∧ (∀ i, v i ∈ E) ∧
        Joint.Strip.Positive (fun n => Joint.Strip.mean (ρ n)
          (fun p => ‖∫ y, ∏ i, lineProjection (cells (B.val.base.L 0).μ d) d (χ i (v i))
            (a i ∘ A.originalZero B) (A.translateZero B (p,p) i y) ∂A.bottom B w‖)) := by
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  obtain ⟨w,⟨lines,mix,dec,read,he⟩,hw,nz,hb,_⟩ := conditional_single A B extn hf₀ hn
    (hlines.and ((A.joined_mixture B).and (A.bottom_code B hd))) P hP
  have hS : Sides (μ.map (encode U o.hb)) (globalPoint A B w) := hw.occ.marginal
  have hf (i : o.s) : BM (f i.val) := hf₀ i.val
  obtain ⟨a,ba,na,ca,hv⟩ := lines.response.common_terms hw.read hw.sides hw.lift hw.events
    dec mix (hd.measurable.mono hd.le le_rfl) read he hχ lines.orth lines.normal
    (hr.measurable.comap_le.trans hr.le) hdx (fun i : o.s => i.val = Sum.inl o.i) lines.identity
    hf nz (fun i hi => (hr.condExp (hf i).int).trans (by rw [hi]; exact centered))
    (hw.occ.keep o.s) (fun n => double_prob (q := ρ n) (A.hl n)) o.minimal.1 (hS.keep o.s)
    (fun p => (pointLaw.sides (hu := o.hu) (hc := o.hc) p).keep o.s) hw.time hw.layouts hb
  obtain ⟨E,v,he,pe,ve,pos⟩ := hv
  refine ⟨w,hw,a,ba,na,fun i hi => (hr.condExp (ba i).int).symm.trans (ca i hi),
    E,v,he,pe,ve,positive_fst A.hl ?_ pos⟩
  intro p
  simp_rw [fun j => translate_fst A B p j]

end Single.Failure
end Dynamics.JointRotation.Join
