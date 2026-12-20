import Dynamics.SevenSyncEligible

/-! # Recovering a typical tuple with local and global values fixed

The conull assertion to be retained on tuples need not be a measurable
predicate. Project the joint law onto the specified slot and global
label and disintegrate it only after verifying the product identity.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1600

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]

namespace FixedBase
variable {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
    {W : I → N → Set Q} {E : N → I → U → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
include h

theorem local_global_law (i : I) :
    (ρ ⊗ₘ π).map (fun z => (e i z.2,z.1)) = ν.prod ρ := by
  ext s hs
  have mf : Measurable (fun z : Q × Q => (e i z.2,z.1)) := ((h.meas i).comp measurable_snd).prodMk measurable_fst
  rw [Measure.map_apply mf hs,Measure.compProd_apply (mf hs),Measure.prod_apply_symm hs]
  refine lintegral_congr_ae ?_
  filter_upwards [h.side] with b hb
  exact (hb i).measure_preimage (measurable_prodMk_right hs).nullMeasurableSet

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π] in
theorem sampled_binary [Countable N] :
    ∀ᵐ z ∂ρ ⊗ₘ π, ∀ i n, z.2 ∈ W i n ↔ e i z.2 ∈ D n ∧ z.1 ∈ E n i (e i z.2) := by
  apply Measure.ae_compProd_of_ae_ae _ h.binary
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_
  have mw : MeasurableSet {z : Q × Q | z.2 ∈ W i n} := measurable_snd (h.event i n)
  have me : MeasurableSet {z : Q × Q | e i z.2 ∈ D n ∧ z.1 ∈ E n i (e i z.2)} :=
    (((h.meas i).comp measurable_snd) (h.dom n)).inter
      ((((h.meas i).comp measurable_snd).prodMk measurable_fst) (h.sets n i))
  simp only [iff_iff_implies_and_implies,imp_iff_not_or]
  exact (mw.compl.union me).inter (me.compl.union mw)

theorem local_global_witness [Countable N] [StandardBorelSpace U] [StandardBorelSpace Q]
    (i : I) {good : Q → Prop} (hg : ∀ᵐ q ∂ρ, good q) :
    ∀ᵐ t ∂ν, ∀ᵐ b ∂ρ, ∃ q, e i q = t ∧ good q ∧
      ∀ n, q ∈ W i n ↔ t ∈ D n ∧ b ∈ E n i t := by
  have snd : (ρ ⊗ₘ π).map Prod.snd = ρ := (Measure.snd_compProd ρ π).trans h.glob.symm
  have good' : ∀ᵐ z ∂ρ ⊗ₘ π, good z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (show ∀ᵐ q ∂(ρ ⊗ₘ π).map Prod.snd, good q by
      rw [snd]; exact hg)
  have witness := Plane.ae_sections (f := fun z : Q × Q => (e i z.2,z.1)) (((h.meas i).comp measurable_snd).prodMk measurable_fst)
    (good'.and h.sampled_binary)
  rw [h.local_global_law i] at witness
  filter_upwards [Measure.ae_ae_of_ae_prod witness] with t ht
  filter_upwards [ht] with b hb
  obtain ⟨⟨b',q⟩,eq,hq,hq'⟩ := hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨q,rfl,hq,hq' i⟩

end FixedBase
end Dynamics.JointRotation.Join.Profiles
