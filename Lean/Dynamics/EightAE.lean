import Dynamics.EightSeqStandard
import Dynamics.EightPhases

/-! # Passing from almost everywhere identities to an honest group action

We take measurable maps in both directions. The inverse identities and
commutation may fail on null sets. A countable intersection over words
produces one invariant conull set for all slots and all integer times.
Even the diagonal in the underlying measurable space need not be measurable.
-/
open Filter MeasureTheory Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1800

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Negative times iterate the specified measurable inverse. -/
def signed (T S : X → X) : ℤ → X → X
  | .ofNat n => T^[n]
  | .negSucc n => S^[n+1]

omit [MeasurableSpace X] in
theorem signed_perm (P : Equiv.Perm X) (z : ℤ) :
    signed P ⇑P⁻¹ z = ⇑(P ^ z) := by
  cases z with
  | ofNat n => rw [signed,Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
  | negSucc n =>
    rw [signed,Int.negSucc_eq,zpow_neg,← Nat.cast_succ,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]

private theorem core {κ : Type} [Countable κ] (F : κ → X → X)
    (hF : ∀ i, MeasurePreserving (F i) μ μ) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧
      (∀ x ∈ D, p x) ∧ (∀ i x, x ∈ D → F i x ∈ D) := by
  obtain ⟨t,ht,mt,nt⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let W : List κ → X → X := fun w x => w.foldl (fun y i => F i y) x
  have hw (w : List κ) : MeasurePreserving (W w) μ μ := by
    induction w with
    | nil => exact MeasurePreserving.id μ
    | cons i w ih => exact ih.comp (hF i)
  have ht' : ∀ᵐ x ∂μ, x ∈ tᶜ := by
    rwa [ae_iff, show {x | ¬ x ∈ tᶜ} = t by ext; simp]
  refine ⟨{x | ∀ w, W w x ∈ tᶜ},?_,?_,?_,?_⟩
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun w => mt.compl.preimage (hw w).measurable
  · exact ae_all_iff.mpr fun w => (hw w).quasiMeasurePreserving.ae ht'
  · intro x hx
    by_contra h
    exact hx [] (ht h)
  · intro i x hx w
    exact hx (i :: w)

private theorem inv_preserving {T S : X → X} (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (h : ∀ᵐ x ∂μ, S (T x) = x) : MeasurePreserving S μ μ := by
  refine ⟨hS,?_⟩
  calc
    μ.map S = (μ.map T).map S := congrArg (fun ν : Measure X => ν.map S) hT.map_eq.symm
    _ = μ.map (S ∘ T) := Measure.map_map hS hT.measurable
    _ = μ.map id := Measure.map_congr h
    _ = μ := Measure.map_id

private theorem ergodic_replace {T G : X → X} (hT : Ergodic T μ) (hG : Measurable G)
    (he : G =ᵐ[μ] T) : Ergodic G μ := by
  refine ⟨⟨hG,(Measure.map_congr he).trans hT.map_eq⟩,⟨?_⟩⟩
  intro s hs e
  apply hT.quasiErgodic.aeconst_set₀ hs.nullMeasurableSet
  exact (show T ⁻¹' s =ᵐ[μ] G ⁻¹' s from he.mono fun _ hx => congrArg s hx.symm).trans
    (EventuallyEq.of_eq e)

structure AEFam (μ : Measure X) (T S : ι → X → X) : Prop where
  erg : ∀ i, Ergodic (T i) μ
  inv : ∀ i, Measurable (S i)
  left : ∀ i, ∀ᵐ x ∂μ, S i (T i x) = x
  right : ∀ i, ∀ᵐ x ∂μ, T i (S i x) = x
  comm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x)

structure AEAction (μ : Measure X) (T S : ι → X → X) : Prop where
  mp : ∀ i, MeasurePreserving (T i) μ μ
  inv : ∀ i, Measurable (S i)
  left : ∀ i, ∀ᵐ x ∂μ, S i (T i x) = x
  right : ∀ i, ∀ᵐ x ∂μ, T i (S i x) = x
  comm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x)

omit [MeasurableSpace X] in
private theorem iterates {A B : X → X} {D : Set X} (e : ∀ x ∈ D, A x = B x)
    (h : ∀ x ∈ D, A x ∈ D) (n : ℕ) (x : X) (hx : x ∈ D) : A^[n] x = B^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply,ih _ (h x hx),e x hx]

variable [Fintype ι] {T S : ι → X → X}

/-- One strict family on the original space simultaneously represents every
integer power, including every choice of negative exponents. -/
theorem AEAction.strictify (h : AEAction μ T S) :
    ∃ P : ι → Equiv.Perm X, (∀ i, MeasurePreserving (P i) μ μ) ∧
      (∀ i, Measurable ⇑(P i)⁻¹) ∧ (∀ i j, Commute (P i) (P j)) ∧
      ∀ᵐ x ∂μ, ∀ i z, signed (T i) (S i) z x = (P i ^ z) x := by
  let F : ι ⊕ ι → X → X := Sum.elim T S
  have hf : ∀ i, MeasurePreserving (F i) μ μ := by
    rintro (i|i)
    · exact h.mp i
    · exact inv_preserving (h.mp i) (h.inv i) (h.left i)
  have hp : ∀ᵐ x ∂μ, (∀ i, S i (T i x) = x) ∧ (∀ i, T i (S i x) = x) ∧
      (∀ i j, T i (T j x) = T j (T i x)) :=
    (ae_all_iff.mpr h.left).and ((ae_all_iff.mpr h.right).and
      (ae_all_iff.mpr fun i => ae_all_iff.mpr (h.comm i)))
  obtain ⟨D,mD,hD,ok,stable⟩ := core F hf hp
  have ft (i : ι) : ∀ x ∈ D, T i x ∈ D := stable (.inl i)
  have fs (i : ι) : ∀ x ∈ D, S i x ∈ D := stable (.inr i)
  let P (i : ι) : Equiv.Perm X :=
    { toFun := D.piecewise (T i) id
      invFun := D.piecewise (S i) id
      left_inv := by
        intro x
        by_cases hx : x ∈ D
        · simp [Set.piecewise,hx,ft i x hx,(ok x hx).1 i]
        · simp [Set.piecewise,hx]
      right_inv := by
        intro x
        by_cases hx : x ∈ D
        · simp [Set.piecewise,hx,fs i x hx,(ok x hx).2.1 i]
        · simp [Set.piecewise,hx] }
  have toT (i : ι) (x : X) (hx : x ∈ D) : P i x = T i x := Set.piecewise_eq_of_mem _ _ _ hx
  have toS (i : ι) (x : X) (hx : x ∈ D) : (P i)⁻¹ x = S i x := Set.piecewise_eq_of_mem _ _ _ hx
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i
    exact ⟨(h.mp i).measurable.piecewise mD measurable_id,
      (Measure.map_congr (hD.mono (toT i))).trans (h.mp i).map_eq⟩
  · exact fun i => (h.inv i).piecewise mD measurable_id
  · intro i j
    apply Equiv.ext
    intro x
    change P i (P j x) = P j (P i x)
    by_cases hx : x ∈ D
    · rw [toT j x hx,toT i x hx,toT i _ (ft j x hx),toT j _ (ft i x hx),(ok x hx).2.2 i j]
    · have e (k : ι) : P k x = x := Set.piecewise_eq_of_not_mem _ _ _ hx
      rw [e j,e i,e j]
  · filter_upwards [hD] with x hx
    intro i z
    rw [← signed_perm]
    cases z with
    | ofNat n => exact iterates (fun y hy => (toT i y hy).symm) (ft i) n x hx
    | negSucc n => exact iterates (fun y hy => (toS i y hy).symm) (fs i) (n+1) x hx

theorem AEFam.strictify (h : AEFam μ T S) :
    ∃ P : ι → Equiv.Perm X, (∀ i, Ergodic (P i) μ) ∧
      (∀ i, Measurable ⇑(P i)⁻¹) ∧ (∀ i j, Commute (P i) (P j)) ∧
      ∀ᵐ x ∂μ, ∀ i z, signed (T i) (S i) z x = (P i ^ z) x := by
  have ha : AEAction μ T S :=
    ⟨fun i => (h.erg i).toMeasurePreserving,h.inv,h.left,h.right,h.comm⟩
  obtain ⟨P,mp,hi,co,eq⟩ := ha.strictify
  refine ⟨P,fun i => ergodic_replace (h.erg i) (mp i).measurable ?_,hi,co,eq⟩
  filter_upwards [eq] with x hx
  simpa [signed] using (hx i 1).symm

end Dynamics.JointRotation.Sequences
