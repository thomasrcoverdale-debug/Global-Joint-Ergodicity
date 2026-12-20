import Dynamics.EightKuca
import Dynamics.EightAEProject

/-! # Both sides of Problem 1 modulo null sets
The eigenfunction side now uses arbitrary probability spaces, measurable
inverses and commutation a.e. The finite averages and the product of
conditional expectations have actual L² representatives. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {a : ι → ℕ → ℤ} {T S : ι → X → X} {P : ι → Equiv.Perm X}

def AEGood (a : ι → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V W : ι → Y → Y), AEAction ν V W →
    ∀ F Z : ι → Lp ℂ ∞ ν,
    (∀ i, ∀ᵐ x ∂ν, Z i (V i x) = Z i x ∧ F i (V i x) = Z i x * F i x ∧
      (‖F i x‖ = 0 ∨ ‖F i x‖ = 1) ∧ (F i x = 0 → Z i x = 0)) →
    ∃ (v : ℕ → Lp ℂ 2 ν) (p : Lp ℂ 2 ν),
      (∀ᵐ x ∂ν, (∀ N : ℕ, v N x =
        (∑ n ∈ range N, ∏ i, F i (signed (V i) (W i) (a i (n+1)) x)) / (N:ℂ)) ∧
        p x = ∏ i, ν[⇑(F i)|invariants (V i)] x) ∧
      Tendsto v atTop (𝓝 p)

omit [IsProbabilityMeasure μ] in
theorem represented_element {v : Lp ℂ 2 μ} {f : X → ℂ} (e : ⇑v =ᵐ[μ] f) :
    element μ f = v := by
  have hf := (memLp_congr_ae e).mp (Lp.memLp v)
  rw [element,dif_pos hf]
  exact Lp.ext (hf.coeFn_toLp.trans e.symm)

theorem Fourier.aeGood (h : Fourier a) : AEGood a := by
  intro Y _ ν _ V W ha F Z hz
  obtain ⟨U,mp,hi,_,e⟩ := ha.strictify
  have hu i := pres_of_maps (mp i) (hi i)
  have eq (i : ι) : V i =ᵐ[ν] U i := by
    filter_upwards [e] with x hx
    simpa [signed] using hx i 1
  have hf (i : ι) : EigenOn ν (U i) (F i) := by
    refine ⟨essential_of_class _,Z i,essential_of_class _,?_⟩
    filter_upwards [eq i,hz i] with x hx he
    rw [← hx]; exact he
  let p (x : Y) := ∏ i, ν[⇑(F i)|invariants (U i)] x
  have hp : MemLp p 2 ν := by
    have m : AEMeasurable p ν := univ.aemeasurable_prod fun i _ =>
      (stronglyMeasurable_condExp.mono (invariants_le (U i))).aemeasurable
    refine MemLp.of_bound m.aestronglyMeasurable 1 ?_
    filter_upwards [ae_all_iff.mpr fun i => (hf i).projection (hu i),
      ae_all_iff.mpr fun i => (hf i).bdd] with x hx hb
    unfold p
    rw [norm_prod]
    have b (i : ι) : ‖ν[⇑(F i)|invariants (U i)] x‖ ≤ 1 := by
      obtain ⟨w,_,hw⟩ := hx i
      rw [hw]
      split
      · exact hb i
      · simp
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => b i)).trans (by simp)
  let v (N : ℕ) := (N:ℂ)⁻¹ • ∑ n ∈ range N, rowClass a hu F n
  refine ⟨v,hp.toLp p,?_,?_⟩
  · filter_upwards [hp.coeFn_toLp,ae_all_iff.mpr (class_mean_ae a hu F),e,
      ae_all_iff.mpr fun i => projection_ae_eq (ha.mp i) (hu i) (eq i) (F i)] with x hx hv he hi'
    refine ⟨fun N => ?_,hx.trans (prod_congr rfl fun i _ => (hi' i).symm)⟩
    simp_rw [he]
    exact hv N
  · have l := eigen_limit h hu hf
    unfold InvariantLimit at l
    change Tendsto _ _ (𝓝 (element ν p)) at l
    rw [element,dif_pos hp] at l
    exact l.congr' (Eventually.of_forall fun N => represented_element (class_mean_ae a hu F N))

theorem AEGood.standard (h : AEGood a) : GoodForEquidistribution a := by
  intro Y _ _ ν _ U hu co f hf
  have mp (i : ι) : MeasurePreserving (U i) ν ν := by simpa using hu i 1
  have ha : AEAction ν (fun i => U i) (fun i => ⇑(U i)⁻¹) := by
    refine ⟨mp,fun i => ?_,fun i => ae_of_all _ (Equiv.symm_apply_apply (U i)),
      fun i => ae_of_all _ (Equiv.apply_symm_apply (U i)),fun i j => ?_⟩
    · simpa using (hu i (-1)).measurable
    · exact ae_of_all _ fun x => DFunLike.congr_fun (co i j).eq x
  choose z ez hz using fun i => (hf i).2
  choose F eF using fun i => class_of_essential (hf i).1
  choose Z eZ using fun i => class_of_essential (ez i)
  have key (i : ι) : ∀ᵐ x ∂ν, Z i (U i x) = Z i x ∧ F i (U i x) = Z i x * F i x ∧
      (‖F i x‖ = 0 ∨ ‖F i x‖ = 1) ∧ (F i x = 0 → Z i x = 0) := by
    filter_upwards [hz i,eF i,eZ i,(mp i).quasiMeasurePreserving.ae (eF i),
      (mp i).quasiMeasurePreserving.ae (eZ i)] with x hx ef ev ef' ev'
    rw [← ef',← ev',← ef,← ev]
    exact hx
  obtain ⟨v,p,rep,lim⟩ := h ν _ _ ha F Z key
  have ep : ⇑p =ᵐ[ν] fun x => ∏ i, ν[f i|invariants (U i)] x := by
    filter_upwards [rep,ae_all_iff.mpr fun i =>
      condExp_congr_ae (m := invariants (U i)) (eF i)] with x hx he
    exact hx.2.trans (prod_congr rfl fun i _ => (he i).symm)
  unfold InvariantLimit
  rw [represented_element ep]
  refine lim.congr' (Eventually.of_forall fun N => Eq.symm (represented_element ?_))
  filter_upwards [rep,ae_all_iff.mpr fun i => ae_all_iff.mpr fun k : ℤ =>
    (hu i k).quasiMeasurePreserving.ae (eF i)] with x hx he
  simpa only [signed_perm,he] using hx.1 N

/-- Simultaneous a.e. convention on both sides, with genuine L∞ and L² classes. -/
theorem kuca_mod_null (a : ι → ℕ → ℤ) : AECommuting a ↔ AEGood a := by
  rw [kuca_ae,allPhases_iff]
  exact ⟨Fourier.aeGood,fun h => good_necessary h.standard⟩

end Dynamics.JointRotation.Sequences
