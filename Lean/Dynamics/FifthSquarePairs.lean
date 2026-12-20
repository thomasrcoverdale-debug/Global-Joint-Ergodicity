import Dynamics.FifthSquareOrdered

/-!
# Pair marginals on the actual saturated diagram

Disjoint proper sets of rows or columns have conditionally independent
observations given the full parameter. Thus the ten marginals of a
grouped square follow from geometry alone.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 300000

private theorem independent {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → U} {v : Ω → V} (hu : Measurable u) (hv : Measurable v)
    (h : Stable μ (obs u) (obs v) ⊥) :
    μ.map (fun w => (u w,v w)) = (μ.map u).prod (μ.map v) := by
  haveI := isProbabilityMeasure_map (μ := μ) hu.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  have G : Given μ (obs v) u (fun _ => ()) (Kernel.const Unit (μ.map u)) := by
    apply (given_iff_event_regression hv.comap_le hu measurable_const).mpr
    intro t ht
    refine EventuallyEq.trans ?_ (h _ ⟨t,ht,rfl⟩).symm
    rw [condExp_bot,integral_indicator (hu ht),setIntegral_const]
    simp [Measure.map_apply hu ht,measureReal_def]
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (hu.prodMk hv) (hs.prod ht)]
  change μ (u ⁻¹' s ∩ v ⁻¹' t) = _
  rw [inter_comm,G.2 _ ⟨t,ht,rfl⟩ _ hs,Measure.map_apply hv ht]
  simp

variable {M : Type} {S : Scheme} {D : Layout S M} (a : Axis D) (X : Obj D) (n : ℕ)

/-- Each observable is determined by its own row or column group.
The groups are disjoint and miss at least one active index. -/
def Separated (U V : MeasurableSpace (X.val.base.L (n+2)).X) : Prop :=
  ∃ A R : Finset M, Disjoint A R ∧ A ∪ R ⊂ D.support ∧
    ((U ≤ block (a.slice X (n+1)) A ∧ V ≤ block (a.slice X (n+1)) R) ∨
     (U ≤ block (column X n) A ∧ V ≤ block (column X n) R))

variable {a X n}

theorem Separated.reads {U V : MeasurableSpace (X.val.base.L (n+2)).X}
    (h : a.Separated X n U V) :
    a.Reads X n (X.val.base.L (n+2)).H U V ⊥ := by
  obtain ⟨A,R,hd,hp,h⟩ := h
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · refine ⟨R,A,∅,(sup_le_sup le_rfl hv).trans le_sup_left,
      Or.inl ⟨hd,by rw [Finset.union_comm]; exact hp,hu,?_⟩⟩
    rw [sup_bot_eq]
    refine sup_le le_rfl (iSup_le fun j => ?_)
    unfold retained Layout.partialJoint
    simp only [Field.read,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup]
    exact sup_le (X.property.restrictParam (a.first (n+1) j))
      (iSup_le fun k => False.elim (Finset.not_mem_empty _ k.property))
  · have empty : (∅ : Finset M) ⊂ D.support :=
      lt_of_le_of_lt (α := Finset M) (Finset.empty_subset _) hp
    refine ⟨∅,A,R,sup_le_sup le_sup_left hv,
      Or.inr ⟨empty,hd,hp,hu,?_⟩⟩
    rw [sup_bot_eq]
    refine iSup_le fun j => ?_
    unfold columnBase
    rw [a.empty]
    exact X.property.restrictParam (D.last (n+1) j)

variable {Q U V : Type} [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty (X.val.base.L (n+2)).X]
    {q : (X.val.base.L (n+2)).X → Q} {u : (X.val.base.L (n+2)).X → U}
    {v : (X.val.base.L (n+2)).X → V}

/-- Property 1 for any two observations of disjoint proper groups. -/
theorem Separated.pair (h : a.Separated X n (obs u) (obs v))
    (sat : Saturated D X) (closed : a.ClosedTests)
    (hq : Measurable q) (full : obs q = (X.val.base.L (n+2)).H)
    (hu : Measurable u) (hv : Measurable v) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q, let ρ := cells (X.val.base.L (n+2)).μ q b
      ρ.map (fun w => (u w,v w)) = (ρ.map u).prod (ρ.map v) := by
  letI : Nonempty U := Nonempty.map u inferInstance
  let e := fun _ : V => ()
  have eq : obs (e ∘ v) = ⊥ := MeasurableSpace.comap_const ()
  have r := h.reads
  rw [← full,← eq] at r
  have g := Reads.disintegrate (a := a) (X := X) (n := n) (e := e)
    r sat closed hq hu hv measurable_const
  rw [eq] at g
  exact g.mono fun _ h' => independent hu hv h'

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
