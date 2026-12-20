import Dynamics.EightFamiliesPowerComponents

/-! # From component return powers to the global invariant product

No measurable enumeration of the partitions in the components is used.
A single-slot limit on both levels identifies the global invariant
projection inside almost every component by subsequence uniqueness. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence Residues
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2200

variable {ι X : Type} [Fintype ι] {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
    {T : Equiv.Perm X} {a : ι → ℕ → ℤ} {f : ι → X → ℂ} {g : X → ℂ}

omit [Fintype ι] in
private theorem slot_limit {b : Unit → ℕ → ℤ} (h : Fourier b) (ht : Pres μ T)
    (hg : BM g) :
    Tendsto (fun n => element μ (plain b (fun _ => T) (fun _ => g) n)) atTop
      (𝓝 (element μ μ[g|invariants T])) := by
  have t : Tendsto (fun n => element μ (plain b (fun _ => T) (fun _ => g) n)) atTop
      (𝓝 (element μ (fun x => ∏ _ : Unit, μ[g|invariants T] x))) :=
    single_invariant h ht (f := fun _ => g) (fun _ => hg)
  simpa only [Fintype.prod_unique] using t

omit [Fintype ι] [StandardBorelSpace X] in
private theorem slot_rep (T : Equiv.Perm X) (hg : BM g) :
    ⇑(element μ μ[g|invariants T]) =ᵐ[μ] μ[g|invariants T] := by
  obtain ⟨mg,B,_,bg⟩ := hg
  have h : MemLp g 2 μ := MemLp.of_bound mg.aestronglyMeasurable B (ae_of_all μ bg)
  have e := (memLp_congr_ae (h.condExpL2_ae_eq_condExp (𝕜 := ℂ)
    (invariants_le T))).mp (Lp.memLp _)
  rw [element,dif_pos e]
  exact e.coeFn_toLp

omit [Fintype ι] in
theorem invariant_on_laws {b : Unit → ℕ → ℤ} (h : Fourier b) (ht : Pres μ T)
    (hg : BM g) (hm : m ≤ m₀) :
    ∀ᵐ x ∂μ, Pres (condExpKernel μ m x) T →
      localMean (invariants T) μ g =ᵐ[condExpKernel μ m x]
        (condExpKernel μ m x)[g|invariants T] := by
  let F := plain b (fun _ => T) (fun _ => g)
  have hu : Measurable ⇑T := by simpa using (ht 1).measurable
  have hi : Measurable ⇑T⁻¹ := by simpa using (ht (-1)).measurable
  have bf (n) : BM (F n) := plain_bm b (fun _ => hu) (fun _ => hi) (fun _ => hg) n
  have eq : μ[g|invariants T] =ᵐ[μ] localMean (invariants T) μ g :=
    condExp_ae_eq_integral_condExpKernel (invariants_le T) hg.int
  obtain ⟨s,hs,t⟩ := raw_subsequence (F := F) (slot_limit h ht hg)
    (fun n => element_ae (bf n)) ((slot_rep T hg).trans eq)
  filter_upwards [transfer_set hm t] with x hx hp
  obtain ⟨r,hr,t'⟩ := raw_subsequence (F := F ∘ s) ((slot_limit h hp hg).comp hs.tendsto_atTop)
    (fun n => element_ae (bf (s n))) (slot_rep T hg)
  filter_upwards [hx,t'] with y hy hy'
  exact tendsto_nhds_unique (hy.comp hr.tendsto_atTop) hy'

theorem joint_components_limit (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) (hm : m ≤ m₀)
    (hs : ∀ᵐ x ∂μ, (∀ i, Pres (condExpKernel μ m x) (U i)) ∧
      (∃ s, ReturnPowers s (condExpKernel μ m x) U)) : InvariantLimit a μ U f := by
  have mp (i) : Measurable ⇑(U i) := by simpa using (hu i 1).measurable
  have hi (i) : Measurable ⇑(U i)⁻¹ := by simpa using (hu i (-1)).measurable
  let v := plain a U f
  let p (x : X) := ∏ i, localMean (invariants (U i)) μ (f i) x
  choose C hC b using fun i => (hf i).2
  let B := ∏ i, C i
  have nn : 0 ≤ B := prod_nonneg fun i _ => hC i
  have bp (x) : ‖p x‖ ≤ B := by
    unfold p
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => localMean_bound _ μ (b i) x)
  have hp : BM p := ⟨Finset.measurable_prod _
    (fun i _ => (localMean_bm μ (invariants_le (U i)) (hf i)).1),B,nn,bp⟩
  have hv (N) : BM (v N) := plain_bm a mp hi hf N
  have eq : (fun x => ∏ i, μ[f i|invariants (U i)] x) =ᵐ[μ] p := by
    filter_upwards [ae_all_iff.mpr fun i => condExp_ae_eq_integral_condExpKernel
      (invariants_le (U i)) ((hf i).int (μ := μ))] with x hx
    exact prod_congr rfl fun i _ => hx i
  apply (l2_err_iff hv hp eq).mpr
  refine lift_integrals hm (fun n => ((hv n).1.sub hp.1).norm.pow_const 2)
    (C := (B+B)^2) ?_ ?_
  · intro n x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (plain_bound a U hC b n x) (bp x))) _
  filter_upwards [hs,ae_all_iff.mpr fun i => invariant_on_laws (h.slot i) (hu i) (hf i) hm]
    with x hx hix
  obtain ⟨hx,s,hs⟩ := hx
  letI : MeasurableSpace X := m₀
  let ν := condExpKernel μ m x
  have ec : (fun y => ∏ i, ν[f i|invariants (U i)] y) =ᵐ[ν] p := by
    filter_upwards [ae_all_iff.mpr fun i => hix i (hx i)] with y hy
    exact prod_congr rfl fun i _ => (hy i).symm
  exact (l2_err_iff hv hp ec).mp (return_powers_limit h hx co hf hs)

end Dynamics.JointRotation.Sequences
