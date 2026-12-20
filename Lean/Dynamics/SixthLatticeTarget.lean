import Dynamics.SixthLatticeEnd

/-! # A common target directly from the coupled states

A positive part of the coupling moves the finitely many given centres
into one small patch. Taking a section with the second state fixed
gives a positive patch in the first marginal and a common target.
The two states need only have a joint law absolutely continuous
with respect to the product. -/
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Setting

variable {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U} [IsProbabilityMeasure μ]
    {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace Ω]
    [StandardBorelSpace U] [StandardBorelSpace V]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V}

theorem target_inside (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
    (ac : ρ.map (fun ω => (y ω,x ω)) ≪ ν.prod μ)
    {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
    (mp : ∀ k (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ D.c k) (q +ᵥ D.c k)))
    {A : Set Ω} (mA : MeasurableSet A) (inA : μ ≪ (ρ.restrict A).map x)
    {Z : Set U} (mZ : MeasurableSet Z) (pZ : 0 < μ Z)
    (carr : ∀ᵐ ω ∂ρ, ω ∈ A → Carries (D.name (x ω)) (w (y ω)) (p ω)) :
    ∃ (v : V) (t : L v → D.H) (E : Set U), MeasurableSet E ∧ 0 < μ E ∧ E ⊆ Z ∧
      ∀ u ∈ E, ∃ d : D.Q, Carries (D.name u) t d ∧
        ∀ k, dist (d +ᵥ D.c k) (D.c k) < D.ε k / 80 := by
  let A' := x ⁻¹' Z ∩ A
  have mA' : MeasurableSet A' := (mx mZ).inter mA
  have pA : 0 < ρ A' := by
    apply pos_iff_ne_zero.mpr
    intro hh
    apply pZ.ne'
    apply inA
    rwa [Measure.map_apply mx mZ,Measure.restrict_apply' mA]
  let O (q : D.Q) := ⋂ k : J, {z : J → D.H | dist (z k) (q +ᵥ D.c k) < D.ε k / 80}
  have op (q : D.Q) : IsOpen (O q) := isOpen_iInter_of_finite fun k =>
    isOpen_lt ((continuous_apply k).dist continuous_const) continuous_const
  obtain ⟨s,sc,cov⟩ := isOpen_iUnion_countable O op
  let F (q : D.Q) := A' ∩ ⋂ k : J, {ω | dist (p ω +ᵥ D.c k) (q +ᵥ D.c k) < D.ε k / 80}
  have sub : A' ⊆ ⋃ q ∈ s, F q := by
    intro ω hω
    have h : (fun k => p ω +ᵥ D.c k) ∈ ⋃ q ∈ s, O q := by
      rw [cov]
      refine Set.mem_iUnion.mpr ⟨p ω,Set.mem_iInter.mpr fun k => ?_⟩
      simp [D.ep k]
    obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨q,hq,hω,Set.mem_iInter.mpr fun k => Set.mem_iInter.mp h k⟩
  obtain ⟨q,hq⟩ : ∃ q, ρ (F q) ≠ 0 := by
    by_contra! hn
    exact pA.ne' (measure_mono_null sub ((measure_biUnion_null_iff sc).mpr fun q _ => hn q))
  have mF : MeasurableSet (F q) := mA'.inter (MeasurableSet.iInter fun k =>
    measurableSet_lt (mp k q) measurable_const)
  obtain ⟨v,E,mE,pE,hE⟩ := Param.positive_section x y mx my ac mF (pos_iff_ne_zero.mpr hq) carr
  refine ⟨v,fun a => -q +ᵥ w v a,E,mE,pE,?_,fun u hu => ?_⟩
  · intro u hu
    obtain ⟨ω,⟨hω,_⟩,rfl,_,_⟩ := hE u hu
    exact hω.1
  obtain ⟨ω,⟨hω,small⟩,hx,hy,h⟩ := hE u hu
  have hc := h hω.2
  rw [hx,hy] at hc
  obtain ⟨e,he⟩ := hc
  refine ⟨-q + p ω,⟨e,fun a => ?_⟩,fun k => ?_⟩
  · change -q +ᵥ w v (e a) = _
    rw [he,add_vadd]
  rw [← dist_vadd q,← add_vadd,add_neg_cancel_left]
  exact Set.mem_iInter.mp small k

end Dynamics.Joint.Strip.Labels.Setting
end

