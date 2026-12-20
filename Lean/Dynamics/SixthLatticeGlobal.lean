import Dynamics.SixthLatticeEvents
import Dynamics.SixthTransportReturn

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
open Finset
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

abbrev graphs (o : Failure μ U ρ moving) := pointLaw o.hu o.hc

def globalPoint (w : (B.val.base.L 1).X) := flatten (A.rawLabel B 1 w)

theorem global_lift :
    ∀ᵐ w ∂(B.val.base.L 1).μ, MeasurePreserving (fun y : o.s → (B.val.base.L 0).X =>
       fun j => A.originalZero B (y j)) (A.joined B w).toMeasure
          (keep o.s (globalPoint A B w)).toMeasure := by
  let r := fun h : Cube ι (Model U o.R) 1 => fun i : Slots ι => h (fun _ => i)
  let g := fun t : Slots ι → Model U o.R => fun j : o.s => t j.val
  let z := fun y : o.s → (B.val.base.L 0).X => fun j => A.originalZero B (y j)
  have mr : Measurable r := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mg : Measurable g := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mz : Measurable z := measurable_pi_lambda _ fun _ => (A.originalZero_pres B).measurable.comp (measurable_pi_apply _)
  have e : z ∘ slots B 0 = g ∘ r ∘ A.rawArray B 1 := by
    funext w l
    exact (o.signalView_local A B w l.val).symm
  filter_upwards [A.global_array B 1] with w hw
  refine ⟨mz,?_⟩
  change ((A.globalLaw B 1 w).map (slots B 0)).map z =
     ((A.rawLabel B 1 w).toMeasure.map r).map g
  rw [← hw.map_eq,Measure.map_map mr hw.measurable,Measure.map_map mg (mr.comp hw.measurable)]
  exact (Measure.map_map mz (slots_meas B 0)).trans (congrArg (Measure.map · _) e)

variable {f : Slots ι → Model U o.R → ℂ}
theorem global_signal (hf : ∀ i, BM (f i)) (hn : (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0) :
    (∀ᵐ w ∂(B.val.base.L 1).μ, Occurs (fun n => twice (ρ n)) o.u o.graphs (globalPoint A B w)) ∧
    (∫ w, tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ∂(B.val.base.L 1).μ) ≠ 0 := by
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → Model U o.R)) := borel _
  letI : BorelSpace (ProbabilityMeasure (Slots ι → Model U o.R)) := ⟨rfl⟩
  obtain ⟨δ,hδ,lim,bar,supp⟩ := o.nested.mixture
  haveI := hδ
  have hτ := A.dist 1
  haveI := hτ.1
  have flattenPres : MeasurePreserving (flatten (ι := ι) (K := Model U o.R)) (A.σ 1) δ := by
    refine ⟨flatten_cont.measurable,measure_ext fun G hG => ?_⟩
    erw [integral_map flatten_cont.measurable.aemeasurable hG.aestronglyMeasurable,
      hτ.2 _ (hG.comp flatten_cont),avg,avg]
    simp only [Function.comp_apply,flatten_atom]
    exact (lim _ hG).limUnder_eq
  have hp := flattenPres.comp (A.rawLabel_pres B 1)
  refine ⟨hp.quasiMeasurePreserving.ae supp,?_⟩
  have pos := hn
  choose C hC b using fun i => (hf i).2
  have bm : BM (fun y : Slots ι → Model U o.R => ∏ j ∈ o.s, f j (y j)) := by
    refine ⟨o.s.measurable_prod (fun j _ => (hf j).1.comp (measurable_pi_apply j)),
      _,prod_nonneg (s := o.s) (fun j _ => hC j),fun y => ?_⟩
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => b j _
  haveI := o.probability
  rw [fibre_integral bar bm.int,← hp.map_eq,integral_map hp.measurable.aemeasurable
      (bm.1.stronglyMeasurable.integral_kernel (κ := Ordered.draw)).aestronglyMeasurable] at pos
  simp_rw [kept_integral o.s _ f (fun j => (hf j).1)]
  exact pos


/-- The surviving supported law and all its conditional data at the same point. -/
structure GoodGlobal (w : (B.val.base.L 1).X) : Prop where
  sides : Sides (A.bottom B w) (A.joined B w)
  time : ∀ a j, MeasurePreserving (A.translateZero B a j) (A.bottom B w) (A.bottom B w)
  read : MeasurePreserving (A.originalZero B) (A.bottom B w) (μ.map (encode U o.hb))
  events : SlotEvents (A.joined B w) (A.originalZero B)
  lift : MeasurePreserving (fun y : o.s → (B.val.base.L 0).X =>
       fun j => A.originalZero B (y j)) (A.joined B w).toMeasure
          (keep o.s (globalPoint A B w)).toMeasure
  occ : Occurs (fun n => twice (ρ n)) o.u o.graphs (globalPoint A B w)
  layouts : ∀ a, MeasurePreserving (fun y j => A.originalZero B (A.translateZero B a j y))
      (A.bottom B w) (keep o.s (o.graphs a)).toMeasure

theorem good_globals (extn : Nonempty (Map A.raw B.val)) (hf : ∀ i, BM (f i)) (hn : (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0) :
    ∀ᵐ w ∂(B.val.base.L 1).μ, GoodGlobal A B w := by
  let r := B.val.base.preserve (A.layout.last 0 A.ref)
  filter_upwards [global_events A B extn,A.global_sides B,global_lift A B,
    r.quasiMeasurePreserving.ae (A.global_original B),r.quasiMeasurePreserving.ae (A.global_translate B),
    (global_signal A B hf hn).1] with w he hs hl hx ht ho
  exact ⟨hs,ht,hx,he,hl,ho,A.translated_layouts B _ hx⟩

theorem select_global (extn : Nonempty (Map A.raw B.val)) (hf : ∀ i, BM (f i)) (hn : (∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν) ≠ 0)
    {Good : (B.val.base.L 1).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 1).μ, Good w)
    {J : Type} [Countable J] (P : J → Set (B.val.base.L 1).X) :
    ∃ w, Good w ∧ GoodGlobal A B w ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
      RobustProfiles (B.val.base.L 1).μ P w := by
  obtain ⟨ho,hne⟩ := global_signal A B hf hn
  obtain ⟨w,⟨hw,hw'⟩,_,nz,hp⟩ := choose_profile ho hne (hg.and (good_globals A B extn hf hn)) P
  exact ⟨w,hw,hw',nz,hp⟩

end Single.Failure
end Dynamics.JointRotation.Join
