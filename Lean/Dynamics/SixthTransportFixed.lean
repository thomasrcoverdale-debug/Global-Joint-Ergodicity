import Dynamics.SixthTransportBaseTransfer
import Dynamics.SixthSignalRich

/-! # Fixed profiles and arbitrary simultaneous conditions at the selected global -/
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

def FixedReturn (d : (B.val.base.L 0).X → ℕ → Bool)
    (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ)
    (Good : (B.val.base.L 1).X → Prop) : Prop :=
  ∃ w, Good w ∧ GoodGlobal A B w ∧ LocalLines A B d P χ w ∧
    ∃ a : o.s → Model U o.R → ℂ,
      (∀ i, BM (a i)) ∧ tensorValue a (keep o.s (globalPoint A B w)) ≠ 0 ∧
      (∀ i : o.s, i.val = o.i → (μ.map (encode U o.hb))[a i|centerField o] =ᵐ[μ.map (encode U o.hb)] 0) ∧
      ∃ (E : Finset J) (v : o.s → J), (∀ j ∈ E, w ∈ P j) ∧
        0 < baseFibre A B w {z | ∀ j ∈ E, z ∈ P j} ∧ (∀ i, v i ∈ E) ∧
        Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
          (fun p => ‖∫ y, ∏ i, lineProjection (cells (B.val.base.L 0).μ d) d (χ i (v i))
            (a i ∘ A.originalZero B) (A.translateZero B p i y) ∂A.bottom B w‖))

theorem Marked.return_fixed (extn : Nonempty (Map A.raw B.val)) (h : o.Marked o.index f)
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
    FixedReturn A B d P χ Good := by
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  have H := names_transfer A B hd hP bm ident orth normal named
  have lines : ∀ᵐ w ∂(B.val.base.L 1).μ, LocalLines A B d P χ w := by
    filter_upwards [H,rich_responses A B sat hd,named] with w hw resp hn
    unfold NamesOver at hw
    refine ⟨resp P χ hn,hw.orth,fun i j _ => hw.normal i j,?_⟩
    intro i _
    obtain ⟨j,hp,he⟩ := ident i
    exact ⟨j,by rw [hp]; trivial,he⟩
  obtain ⟨w,⟨gw,hl,mix,dec,read,he⟩,hw,nz,hb,_⟩ := h.conditional_return A B extn
    (good.and (lines.and ((A.joined_mixture B).and (A.bottom_code B hd)))) P hP
  have hS : Sides (μ.map (encode U o.hb)) (globalPoint A B w) := hw.occ.marginal
  have hf (i : o.s) : BM (f i.val) := ⟨h.measurable _,1,zero_le_one,h.bounded _⟩
  obtain ⟨a,ba,na,ca,hv⟩ := hl.response.common_terms hw.read hw.sides hw.lift hw.events
    dec mix (hd.measurable.mono hd.le le_rfl) read he bm hl.orth hl.normal
    (hr.measurable.comap_le.trans hr.le) hdx (fun i : o.s => i.val = o.i) hl.identity
    hf nz (fun i hi => (hr.condExp (hf i).int).trans (by rw [hi]; exact h.centered))
    (hw.occ.keep o.s) (fun n => double_prob (q := ρ n) (A.hl n)) o.minimal.1 (hS.keep o.s)
    (fun p => (pointLaw.sides (hu := o.hu) (hc := o.hc) p).keep o.s) hw.time hw.layouts hb
  exact ⟨w,gw,hw,hl,a,ba,na,fun i hi => (hr.condExp (ba i).int).symm.trans (ca i hi),hv⟩
end Obstruction
end Dynamics.JointRotation.Join
