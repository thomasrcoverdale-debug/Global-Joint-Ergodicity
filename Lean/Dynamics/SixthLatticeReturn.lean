import Dynamics.SixthLatticeGeneral

/-! # From a positive return of a projected tensor to the fixed lattice of (7)
The anchor function has no time shift. Use the unit function and
FibreTransport.no_anchor when the retained family has only moving slots.
The source system need only preserve measure. The matching coupling
restricted to the alignment event must cover the source measure class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical ComplexConjugate InnerProductSpace
namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip
open Dynamics.Joint.Strip.Labels

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {J Y : Type} [MeasurableSpace Y]

variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {η : Measure Y} [IsProbabilityMeasure η] {κ : Kernel U Y} [IsMarkovKernel κ]

variable {X Ω V Γ : Type} [Countable X] [Fintype J] (D : Setting J U) [SecondCountableTopology D.H]
    [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}
    [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [VAddInvariantMeasure Γ U μ]

theorem fixed_of_covered_transport (time : X → J → ℤ) (q : ℕ → X → ℝ) (law : ∀ n, prob (q n))
    (u : Y → U) (hu : Measurable u) (decomp : η = κ ∘ₘ μ)
    (χ f : J → Y → ℂ) (hχ : ∀ j, BM (χ j)) (hf : ∀ j, BM (f j))
    (R : J → ℤ → Y ≃ᵐ Y) (d : FibreTransport D μ κ u χ f R)
    (φ : Y → ℂ) (hφ : BM φ) (anchor : ∀ v, D.I v) (ha : d.Anchor φ anchor)
    (pos : Positive (fun n => mean (q n) (fun t => ‖∫ y, φ y * ∏ j,
      lineProjection κ u (χ j) (f j) (R j (time t j) y) ∂η‖)))
    (sq : ∀ᵐ v ∂μ, ∀ᵐ z ∂(κ v).prod (κ v),
      Tendsto (fun n => square (fun m : ℕ => fun y => f D.i (R D.i m y)) n z) atTop (𝓝 0))
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (generated : ∀ j n, ∃ g : Γ, D.T j n = (g +ᵥ ·))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
    {A : Set Ω} (mA : MeasurableSet A) (inA : μ ≪ (ρ.restrict A).map x)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω))
    (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
    (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
    (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))
    : FixedRelation time q := by
  let ψ := fun j => lineProjection κ u (χ j) (f j)
  let S := fun t j => ⇑(R j (time t j))
  let H := fun t => ∫ y, φ y * ∏ j, ψ j (S t j y) ∂η
  let E := fun t => {v | (∫ y, φ y * ∏ j, ψ j (S t j y) ∂κ v) ≠ 0}
  obtain ⟨mE,C,hC,bound⟩ := conditional_anchor_bound decomp φ hφ ψ
    (fun j => bounded_lineProjection hu (hχ j) (hf j)) S (fun t j => (R j _).measurable)
  let c := lineCoefficient κ (χ D.i) (f D.i)
  let D' : Setting J U := {D with f := fun v => ‖c v‖, anchor := fun v => D.name v (anchor v)}
  have bc : BM c := bounded_lineCoefficient (hχ D.i) (hf D.i)
  obtain ⟨N,_,hc⟩ := bc.2
  obtain ⟨mf,M,hM,bf⟩ := hf D.i
  let F := fun (_ : U) (n : ℕ) (y : Y) => f D.i (R D.i n y)
  have keep (j n) : MeasurePreserving (D.T j n) μ μ := by
    rw [ident]
    exact pres j n
  have inv (n : ℤ) (v : U) : D.T D.i (-n) (D.T D.i n v) = v := by
    rw [ident,ident,zpow_neg,Equiv.Perm.inv_apply_self]
  obtain ⟨g,mg,bg,hg,move⟩ := d.representatives D.i (keep D.i) inv a sur
  refine fixed_of_covered_coupling D' time q law H pos E mE C hC bound B acts T pres ident generated commute coord
    d.shift x y mx my ac w p mp mA inA carr a sur near meas bc.1.norm (fun _ => norm_nonneg _)
    (max M N) (fun v => (hc v).trans (le_max_right _ _)) (d.pick D.i) ?_
    (fun v => κ v) F g (hM.trans (le_max_left _ _))
    (fun _ n => mf.comp (R D.i n).measurable)
    (fun _ _ _ => (bf _).trans (le_max_left _ _))
    mg bg sq ?_ ?_ ?_
  · filter_upwards [d.selected] with v hv hn
    exact (hv D.i (norm_pos_iff.mp hn)).1
  · filter_upwards [hg,d.coefficient D.i] with v hv h
    refine h.trans_eq (congrArg norm (integral_congr_ae ?_))
    filter_upwards [hv (d.pick D.i v)] with y hy
    simp only [F,hy,Nat.cast_zero]
  · filter_upwards [d.move,move] with v hv he n
    obtain ⟨b,hb⟩ := he n
    refine ⟨b,R D.i n,(hv D.i n).1,fun y => ?_,hb⟩
    simp only [F,Nat.cast_zero,d.zero]
  · intro t
    filter_upwards [d.anchored_event keep ha (time t)] with v hv he
    obtain ⟨active,l,hl,zero⟩ := hv he
    exact ⟨norm_pos_iff.mpr (active D.i),anchor v,l,rfl,hl,zero⟩

end Dynamics.JointRotation.Join
