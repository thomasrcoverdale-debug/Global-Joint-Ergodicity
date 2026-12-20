import Dynamics.EightFamiliesPowers
import Dynamics.EightFamiliesRepeated

/-! # Lifting cell limits with variable periods

A conditional law may have an ergodic power for each map, without
being invariant under the original maps. On each such law the residue
calculation gives the product of the cycle means. Identify each cycle
mean with the restriction of the ambient invariant projection by applying
the same calculation to a single slot and comparing its global limit
along a pointwise convergent subsequence. No uniform bound on periods,
measurable period choices, or permutation convention on the cells is
required. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence Residues
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2200

variable {ι X : Type} [Fintype ι] {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
    {T : Equiv.Perm X} {a : ι → ℕ → ℤ} {f : ι → X → ℂ} {g : X → ℂ}

theorem Fourier.slot (h : Fourier a) (i : ι) : Fourier (fun _ : Unit => a i) := by
  intro z hz
  let θ (j : ι) := if j = i then z () else (1 : Circle)
  have nz : θ ≠ 1 := by
    intro e
    apply hz
    funext j
    cases j
    simpa [θ] using congrFun e i
  refine (h θ nz).congr fun N => ?_
  refine congrArg (· / (N:ℂ)) (sum_congr rfl fun n _ => ?_)
  rw [prod_eq_single i (fun j _ hj => by simp [θ,hj]) (fun hi => False.elim (hi (mem_univ _)))]
  simp [θ]

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem raw_subsequence {F : ℕ → X → ℂ} {v : Lp ℂ 2 μ}
    (lim : Tendsto (fun n => element μ (F n)) atTop (𝓝 v))
    (rep : ∀ n, ⇑(element μ (F n)) =ᵐ[μ] F n) (eq : ⇑v =ᵐ[μ] g) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, Tendsto (fun n => F (s n) x) atTop (𝓝 (g x)) := by
  obtain ⟨s,hs,t⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  filter_upwards [t,ae_all_iff.mpr rep,eq] with x hx hy hz
  rw [← hz]
  exact hx.congr fun n => hy (s n)

variable [StandardBorelSpace X]

omit [Fintype ι] in
theorem transfer_set (hm : m ≤ m₀) {P : X → Prop} (h : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, P y := by
  apply ae_of_ae_trim hm
  refine Measure.ae_ae_of_ae_comp (κ := condExpKernel μ m) ?_
  rw [condExpKernel_comp_trim hm]
  exact h

omit [Fintype ι] in
theorem identify_cycle {b : Unit → ℕ → ℤ} (h : Fourier b) (ht : Pres μ T)
    (hg : BM g) (hm : m ≤ m₀) :
    ∀ᵐ x ∂μ, ∀ q : ℕ, 0 < q → Ergodic (T ^ q) (condExpKernel μ m x) →
      localMean (invariants T) μ g =ᵐ[condExpKernel μ m x]
        fun _ => cycleMean (condExpKernel μ m x) T q g := by
  let p := localMean (invariants T) μ g
  have bp : BM p := localMean_bm μ (invariants_le T) hg
  have hu : Measurable ⇑T := by simpa using (ht 1).measurable
  have hi : Measurable ⇑T⁻¹ := by simpa using (ht (-1)).measurable
  let V := fun _ : Unit => T
  let G := fun _ : Unit => g
  let F := plain b V G
  have bf (n) : BM (F n) := plain_bm b (fun _ => hu) (fun _ => hi) (fun _ => hg) n
  have l : Tendsto (fun n => element μ (F n)) atTop
      (𝓝 (element μ (fun x => μ[g|invariants T] x))) := by
    have t : Tendsto (fun n => element μ (F n)) atTop
        (𝓝 (element μ (fun x => ∏ _ : Unit, μ[g|invariants T] x))) :=
      single_invariant h ht (f := G) (fun _ => hg)
    simpa only [Fintype.prod_unique] using t
  have eq : μ[g|invariants T] =ᵐ[μ] p := condExp_ae_eq_integral_condExpKernel
    (invariants_le T) hg.int
  have ep : ⇑(element μ μ[g|invariants T]) =ᵐ[μ] p := by
    obtain ⟨mp,B,_,bb⟩ := bp
    have mm := (memLp_congr_ae eq).mpr (MemLp.of_bound mp.aestronglyMeasurable B (ae_of_all _ bb)
      (p := 2))
    rw [element,dif_pos mm]
    exact mm.coeFn_toLp.trans eq
  obtain ⟨s,hs,ls⟩ := raw_subsequence l (fun n => element_ae (bf n)) ep
  filter_upwards [transfer_set hm ls] with x hx
  intro q hq he
  let ν := condExpKernel μ m x
  let c := cycleMean ν T q g
  have t : Tendsto (fun n => element ν (F n)) atTop (𝓝 (element ν (fun _ => c))) := by
    have u := powers h (q := fun _ => q) (U := V) (f := G) (μ := ν) (fun _ => hq)
      (fun _ => he) (fun _ => hu) (fun _ => hi) (fun _ _ => Commute.refl T) (fun _ => hg)
    simpa only [F,c,V,G,Fintype.prod_unique] using u
  have cc : BM (fun _ : X => c) := ⟨measurable_const,‖c‖,norm_nonneg _,fun _ => le_rfl⟩
  obtain ⟨r,hr,lr⟩ := raw_subsequence (F := F ∘ s) (t.comp hs.tendsto_atTop)
    (fun n => element_ae (bf (s n))) (element_ae cc)
  filter_upwards [hx,lr] with y hy hy'
  exact tendsto_nhds_unique (hy.comp hr.tendsto_atTop) hy'

variable (m) in
def ReturnPowers (μ : Measure X) [IsProbabilityMeasure μ] (U : ι → Equiv.Perm X) : Prop :=
  m ≤ m₀ ∧
    ∀ᵐ x ∂μ, ∀ i, ∃ q : ℕ, 0 < q ∧ Ergodic (U i ^ q) (condExpKernel μ m x)

theorem return_powers_limit (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) (hr : ReturnPowers m μ U) :
    InvariantLimit a μ U f := by
  obtain ⟨hm,he⟩ := hr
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
  filter_upwards [he,ae_all_iff.mpr fun i => identify_cycle (h.slot i) (hu i) (hf i) hm]
    with x hx hix
  choose q hq erg using hx
  have ec : (fun _ => ∏ i, cycleMean (condExpKernel μ m x) (U i) (q i) (f i))
      =ᵐ[condExpKernel μ m x] p := by
    filter_upwards [ae_all_iff.mpr fun i => hix i (q i) (hq i) (erg i)] with y hy
    exact prod_congr rfl fun i _ => (hy i).symm
  exact (l2_err_iff hv hp ec).mp (powers h hq erg mp hi co hf)

end Dynamics.JointRotation.Sequences
