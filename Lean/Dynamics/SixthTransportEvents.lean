import Dynamics.SixthTransport

/-! # The original regression (T) on the actual global law -/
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

namespace Saturation.Inverse.Ordered.Data
variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s)
  (B : Obj A.layout)
def rawLabel (n : ℕ) (w : (B.val.base.L n).X) : Label ι K n :=
  (B.val.base.observe n w : State ι K n).1

theorem rawLabel_global (extn : Nonempty (Map A.raw B.val)) (n : ℕ) :
    Measurable[B.val.label n] (A.rawLabel B n) := by
  obtain ⟨r⟩ := extn
  have eq : B.val.base.observe n = (r.arrow.proj n).map := funext fun w => (r.arrow.obs n w).symm
  unfold rawLabel
  rw [eq]
  have m : Measurable[globals _ _] (Prod.fst : State ι K n → Label ι K n) :=
    Measurable.of_comap_le le_rfl
  exact m.comp (r.globalMap n)

theorem rawLabel_pres (n : ℕ) :
    MeasurePreserving (A.rawLabel B n) (B.val.base.L n).μ (A.σ n) := by
  have hp : MeasurePreserving Prod.fst (Dynamics.JointRotation.Join.Ordered.initial (A.σ n)) (A.σ n) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact hp.comp (B.val.base.original n)

def globalLaw (n : ℕ) (w : (B.val.base.L n).X) : Measure (B.val.base.L n).X :=
  condExpKernel (B.val.base.L n).μ (B.val.label n) w

instance (n : ℕ) (w : (B.val.base.L n).X) : IsProbabilityMeasure (A.globalLaw B n w) := by
  unfold globalLaw
  infer_instance

def joined (w : (B.val.base.L 1).X) : ProbabilityMeasure (s → (B.val.base.L 0).X) :=
  ⟨(A.globalLaw B 1 w).map (slots B 0),isProbabilityMeasure_map (slots_meas B 0).aemeasurable⟩

end Saturation.Inverse.Ordered.Data

namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

/-- At a global, learning an enlarged slot can supply no extra information
about an original tuple event beyond its visible entry. -/
theorem global_events (extn : Nonempty (Map A.raw B.val)) :
    ∀ᵐ w ∂(B.val.base.L 1).μ, SlotEvents (A.joined B w) (A.originalZero B) := by
  apply events_on_global (I := ↥o.s) (B.val.sub 1) (slots_meas B 0)
    (A.originalZero_pres B).measurable
  intro i
  let j := i.val
  let J : Set (Fin 1 → Slots ι) := {fun _ => j}
  let y := B.val.base.face (A.layout.last 0 j)
  let x := A.originalZero B
  let S := B.val.label 1 ⊔ obs (x ∘ y)
  let H := B.val.label 1 ⊔ obs y
  letI : MeasurableSpace (B.val.base.L 1).X := (B.val.base.L 1).m
  have sh : S ≤ H := by
    unfold S H obs
    rw [← MeasurableSpace.comap_comp]
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (A.originalZero_pres B).measurable.comap_le)
  have hh : H ≤ (B.val.base.L 1).m :=
    sup_le (B.val.sub 1) (B.val.base.preserve _).measurable.comap_le
  have eq : (A.layout.observed 1 J).read B.val = H := by
    change B.val.label 1 ⊔ (⨆ t : J, obs (B.val.base.face (A.layout.vertex 1 t.val))) = _
    apply congrArg ((B.val.label 1) ⊔ ·)
    refine le_antisymm (iSup_le ?_) (le_iSup_of_le (⟨fun _ => j,rfl⟩ : J) le_rfl)
    rintro ⟨t,ht⟩
    change t = (fun _ => j) at ht
    subst t
    exact le_rfl
  have m : Measurable[S] ((observedRow J) ∘ (B.val.base.observe 1 :
      (B.val.base.L 1).X → State ι (Model U o.R) 1)) := by
    letI : MeasurableSpace (B.val.base.L 1).X := S
    refine ((A.rawLabel_global B extn 1).mono le_sup_left le_rfl).prodMk
      (measurable_pi_lambda _ fun t => ?_)
    have ht : t.val = (fun _ => j) := t.property
    have e : (fun w => (B.val.base.observe 1 w : State ι (Model U o.R) 1).2 t.val) = x ∘ y := by
      rw [ht]
      exact funext fun w => o.signalView_local A B w j
    rw [e]
    exact Measurable.of_comap_le le_sup_right
  let g := fun v : State ι (Model U o.R) 1 => fun l : o.s => v.2 (fun _ => l.val)
  have mg : Measurable g := measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp measurable_snd
  have eg : (fun w l => A.originalZero B (slots B 0 w l)) = g ∘ B.val.base.observe 1 := by
    funext w l
    exact (o.signalView_local A B w l.val).symm
  rintro _ ⟨t,ht,rfl⟩
  let F := (g ⁻¹' t).indicator (fun _ => (1:ℝ))
  have fi : Integrable F (Dynamics.JointRotation.Join.Ordered.initial (A.σ 1)) := (integrable_const _).indicator (mg ht)
  have e := A.suffix_extension B J fi
  rw [eq] at e
  have k := stronglyMeasurable_condExp (μ := Dynamics.JointRotation.Join.Ordered.initial (A.σ 1)) (f := F)
    (m := obs (observedRow J))
  have h : StronglyMeasurable[S] (((Dynamics.JointRotation.Join.Ordered.initial (A.σ 1))[F | obs (observedRow J)]) ∘
      B.val.base.observe 1) := k.comp_measurable (Measurable.of_comap_le (by
        rw [MeasurableSpace.comap_comp]
        exact m.comap_le))
  have fEq : ((fun w l => A.originalZero B (slots B 0 w l)) ⁻¹' t).indicator
      (fun _ => (1:ℝ)) = F ∘ B.val.base.observe 1 := by
    rw [eg]
    funext w
    simp only [F,Function.comp_apply,Set.indicator,Set.mem_preimage]
  exact separated_test sh hh (h.aestronglyMeasurable.congr
    (e.symm.trans (condExp_congr_ae fEq.symm.eventuallyEq)))

end Obstruction
end Dynamics.JointRotation.Join
