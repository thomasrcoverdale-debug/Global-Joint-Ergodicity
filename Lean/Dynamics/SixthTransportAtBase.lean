import Dynamics.SixthTransportBase
/-! # Positive projected return for a family chosen after the earlier base -/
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
open Finset Diagonal Saturation.Inverse.Relative Profiles
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
variable [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}
  {f : Slots ι → Model U o.R → ℂ}

def NamesOver (d : (B.val.base.L 0).X → ℕ → Bool) (z : (B.val.base.L 1).X)
    {J : Type} (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ) :=
  NamedFamily ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
    (joint B 0) (fun i => d ∘ (fun v => slots B 0 v i)) (A.globalLaw B 1) P χ

def CanRespond (d : (B.val.base.L 0).X → ℕ → Bool) (w : (B.val.base.L 1).X) : Prop :=
  ∀ {J : Type} (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ),
    NamedAt (cells (B.val.base.L 0).μ d) (joint B 0) (fun i => d ∘ (fun z => slots B 0 z i))
      (A.globalLaw B 1) P χ w →
    FibreResponse (A.globalLaw B 1 w) (joint B 0)
      (fun i => d ∘ (fun z => slots B 0 z i)) (cells (B.val.base.L 0).μ d)
      (A.originalZero B) χ P w

def SelectedReturn (d : (B.val.base.L 0).X → ℕ → Bool) : Prop :=
  ∃ (z : (B.val.base.L 1).X) (J : Type) (_ : Countable J)
    (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ),
    NamesOver A B d z P χ ∧ ∃ w, GoodGlobal A B w ∧ A.bottom B w = A.bottom B z ∧
    LocalLines A B d P χ w ∧ ∃ a : o.s → Model U o.R → ℂ,
      (∀ i, BM (a i)) ∧ tensorValue a (keep o.s (globalPoint A B w)) ≠ 0 ∧
      (∀ i : o.s, i.val = o.i → (μ.map (encode U o.hb))[a i|centerField o] =ᵐ[μ.map (encode U o.hb)] 0) ∧
      ∃ (E : Finset J) (v : o.s → J), (∀ j ∈ E, w ∈ P j) ∧
        0 < baseFibre A B z {l | ∀ j ∈ E, l ∈ P j} ∧ (∀ i, v i ∈ E) ∧
        Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
          (fun p => ‖∫ y, ∏ i, lineProjection (cells (B.val.base.L 0).μ d) d (χ i (v i))
            (a i ∘ A.originalZero B) (A.translateZero B p i y) ∂A.bottom B w‖))

theorem Marked.projected_at_base (extn : Nonempty (Map A.raw B.val)) (h : o.Marked o.index f)
    (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {r : Model U o.R → ℕ → Bool} (hr : FactorCode (μ.map (encode U o.hb)) (centerField o) r)
    (hdx : Measurable[MeasurableSpace.comap d inferInstance,MeasurableSpace.comap r inferInstance]
      (A.originalZero B))
    (respond : ∀ᵐ w ∂(B.val.base.L 1).μ, CanRespond A B d w)
    (names : ∀ᵐ z ∂(B.val.base.L 1).μ, ∃ (J : Type) (_ : Countable J)
      (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ),
      NamesOver A B d z P χ) :
    SelectedReturn A B d := by
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  have good := (good_globals A B extn h).and
    (respond.and ((A.joined_mixture B).and (A.bottom_code B hd)))
  have prior := names.and ((base_bottom A B).and
    (ae_inside (Field.sub B.val (A.layout.earlier 0)) good))
  obtain ⟨z,⟨⟨J,hJ,P,χ,H⟩,bot,hz⟩,sig⟩ := positive_fibre (Field.sub B.val (A.layout.earlier 0))
    (global_signal A B h).2 prior
  unfold NamesOver at H
  have signal : ∃ w, (GoodGlobal A B w ∧ CanRespond A B d w ∧
      (A.joined B w).toMeasure = joint B 0 ∘ₘ A.globalLaw B 1 w ∧
      A.bottom B w = A.bottom B z) ∧
      RobustProfiles (baseFibre A B z) P w ∧
      NamedAt (cells (B.val.base.L 0).μ d) (joint B 0)
        (fun i => d ∘ fun v => slots B 0 v i) (A.globalLaw B 1) P χ w ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
      (A.bottom B w = cells (B.val.base.L 0).μ d ∘ₘ (A.bottom B w).map d) ∧
      (∀ᵐ t ∂(A.bottom B w).map d, ∀ᵐ y ∂cells (B.val.base.L 0).μ d t, d y = t) ∧
      (∀ i : o.s, MeasurePreserving (d ∘ (fun v => slots B 0 v i))
        (A.globalLaw B 1 w) ((A.bottom B w).map d)) := by
    by_contra fail
    apply sig
    apply integral_eq_zero_of_ae
    filter_upwards [hz,bot,H.typical] with w hw eq hh
    by_contra ne
    exact fail ⟨w,⟨hw.1,hw.2.1,hw.2.2.1,eq⟩,hh.1,hh.2,ne,hw.2.2.2⟩
  obtain ⟨w,⟨hw,resp,mix,eq⟩,hb,hname,nz,dec,read,he⟩ := signal
  have lines : LocalLines A B d P χ w := by
    refine ⟨resp P χ hname,?_,?_,?_⟩
    · rw [eq]
      exact H.orth
    · rw [eq]
      exact fun i j _ => H.normal i j
    · intro i _
      obtain ⟨j,hp,hc⟩ := H.identity i
      exact ⟨j,by rw [hp]; trivial,hc⟩
  have hS : Sides (μ.map (encode U o.hb)) (globalPoint A B w) := hw.occ.marginal
  have hf (i : o.s) : BM (f i.val) := ⟨h.measurable _,1,zero_le_one,h.bounded _⟩
  obtain ⟨a,ba,na,ca,hv⟩ := lines.response.common_terms hw.read hw.sides hw.lift hw.events
    dec mix (hd.measurable.mono hd.le le_rfl) read he H.bm lines.orth lines.normal
    (hr.measurable.comap_le.trans hr.le) hdx (fun i : o.s => i.val = o.i) lines.identity
    hf nz (fun i hi => (hr.condExp (hf i).int).trans (by rw [hi]; exact h.centered))
    (hw.occ.keep o.s) (fun n => double_prob (q := ρ n) (A.hl n)) o.minimal.1 (hS.keep o.s)
    (fun p => (pointLaw.sides (hu := o.hu) (hc := o.hc) p).keep o.s) hw.time hw.layouts hb
  exact ⟨z,J,hJ,P,χ,H,w,hw,eq,lines,a,ba,na,fun i hi => (hr.condExp (ba i).int).symm.trans (ca i hi),hv⟩

end Obstruction
end Dynamics.JointRotation.Join
