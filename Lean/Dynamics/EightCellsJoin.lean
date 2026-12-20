import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Joining finite invariant partitions modulo null sets

Each commuting transformation pulls the generating partition of
another one back to a partition measurable in the same invariant field.
Take the tuple of generating labels, discard the null cells, and use
preservation to show that every induced map on the remaining labels
is surjective. All modifications of the original partition are null. -/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Cells

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1800

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X}

/-- Generation of a single invariant field by a finite measurable partition
whose labels are invariant almost everywhere. Null cells are allowed. -/
def FiniteInvariant (μ : Measure X) (T : Equiv.Perm X) : Prop :=
  ∃ (k : ℕ) (c : X → Fin k), Measurable c ∧ (∀ᵐ x ∂μ, c (T x) = c x) ∧
    ∀ s : Set X, MeasurableSet s → (T ⁻¹' s =ᵐ[μ] s) →
      ∃ d : Set (Fin k), s =ᵐ[μ] c ⁻¹' d

private theorem coordinate_action {k : ℕ} {T V : Equiv.Perm X}
    (hv : MeasurePreserving V μ μ) (co : Commute V T)
    (f : X → Fin k) (mf : Measurable f) (inv : ∀ᵐ x ∂μ, f (T x) = f x)
    (gen : ∀ s : Set X, MeasurableSet s → (T ⁻¹' s =ᵐ[μ] s) →
      ∃ d : Set (Fin k), s =ᵐ[μ] f ⁻¹' d) :
    ∃ p : Fin k → Fin k, ∀ᵐ x ∂μ, f (V x) = p (f x) := by
  let E (a : Fin k) := (f ∘ V) ⁻¹' {a}
  have me (a) : MeasurableSet (E a) := (mf.comp hv.measurable) (measurableSet_singleton a)
  have ie (a) : T ⁻¹' E a =ᵐ[μ] E a := by
    filter_upwards [hv.quasiMeasurePreserving.tendsto_ae.eventually inv] with x hx
    change (f (V (T x)) = a) = (f (V x) = a)
    have h : V (T x) = T (V x) := DFunLike.congr_fun co.eq x
    rw [h,hx]
  choose d hd using fun a => gen (E a) (me a) (ie a)
  let p (b : Fin k) := if h : ∃ a, b ∈ d a then h.choose else b
  refine ⟨p,?_⟩
  filter_upwards [ae_all_iff.mpr hd] with x hx
  have read (a) : f (V x) = a ↔ f x ∈ d a := Iff.of_eq (hx a)
  have hit : ∃ a, f x ∈ d a := ⟨_,(read _).mp rfl⟩
  rw [show p (f x) = hit.choose by simp [p,hit]]
  exact (read _).mpr hit.choose_spec

variable [IsProbabilityMeasure μ]

/-- Relabel just the positive-measure fibers. The recovery map preserves
all labels except on the union of the original null fibers. -/
private theorem trim_labels {D : Type} [Fintype D] (f : X → D) :
    ∃ (k : ℕ) (q : D → Fin k) (r : Fin k → D),
      (∀ a, 0 < μ ((q ∘ f) ⁻¹' {a})) ∧ (∀ᵐ x ∂μ, r (q (f x)) = f x) := by
  let P (a : D) := 0 < μ (f ⁻¹' {a})
  have each (a : D) : ∀ᵐ x ∂μ, f x = a → P a := by
    by_cases h : P a
    · exact ae_of_all _ fun _ _ => h
    have zero : μ (f ⁻¹' {a}) = 0 := le_antisymm (le_of_not_gt h) bot_le
    have avoid : ∀ᵐ x ∂μ, f x ≠ a := by
      apply ae_iff.mpr
      simpa only [not_not] using zero
    exact avoid.mono fun _ ne e => (ne e).elim
  have pos : ∀ᵐ x ∂μ, P (f x) := (ae_all_iff.mpr each).mono fun x hx => hx _ rfl
  obtain ⟨x₀,h₀⟩ := pos.exists
  let e := Fintype.equivFin {a // P a}
  let q (a : D) := if h : P a then e ⟨a,h⟩ else e ⟨f x₀,h₀⟩
  let r (i : Fin (Fintype.card {a // P a})) := (e.symm i).val
  refine ⟨_,q,r,?_,?_⟩
  · intro a
    have hq : q (r a) = a := by
      unfold q r
      rw [dif_pos (e.symm a).property]
      exact e.apply_symm_apply a
    refine lt_of_lt_of_le (show 0 < μ (f ⁻¹' {r a}) from (e.symm a).property) (measure_mono ?_)
    intro x hx
    change f x = r a at hx
    change q (f x) = a
    rw [hx,hq]
  · filter_upwards [pos] with x hx
    simp only [r,q,dif_pos hx,Equiv.symm_apply_apply]

omit [IsProbabilityMeasure μ] in
private theorem permutation_action {k : ℕ} {T : Equiv.Perm X}
    (ht : MeasurePreserving T μ μ) (c : X → Fin k) (mc : Measurable c)
    (hp : ∀ a, 0 < μ (c ⁻¹' {a})) (p : Fin k → Fin k)
    (read : ∀ᵐ x ∂μ, c (T x) = p (c x)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ᵐ x ∂μ, c (T x) = σ (c x) := by
  have sur : Function.Surjective p := by
    intro a
    have pos : 0 < μ (T ⁻¹' (c ⁻¹' {a})) := by
      rw [ht.measure_preimage (mc (measurableSet_singleton a)).nullMeasurableSet]
      exact hp a
    obtain ⟨x,hx,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
      (ae_restrict_of_ae read)
    exact ⟨c x,he.symm.trans hx⟩
  exact ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,read⟩

/-- The joint partition consists of positive cells permuted almost
everywhere by each transformation, and refines all invariant events. -/
theorem joint_cells [Fintype ι] {U : ι → Equiv.Perm X}
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (h : ∀ i, FiniteInvariant μ (U i)) :
    ∃ (k : ℕ) (c : X → Fin k) (σ : ι → Equiv.Perm (Fin k)),
      Measurable c ∧ (∀ a, 0 < μ (c ⁻¹' {a})) ∧
      (∀ i, ∀ᵐ x ∂μ, c (U i x) = σ i (c x)) ∧
      ∀ i (s : Set X), MeasurableSet s → (U i ⁻¹' s =ᵐ[μ] s) →
        ∃ d : Set (Fin k), s =ᵐ[μ] c ⁻¹' d := by
  choose k f mf inv gen using h
  let D := ∀ i, Fin (k i)
  let F (x : X) : D := fun i => f i x
  have mp (i) : MeasurePreserving (U i) μ μ := by simpa using hu i 1
  choose p act using fun i j =>
    coordinate_action (mp i) (co i j) (f j) (mf j) (inv j) (gen j)
  obtain ⟨n,q,r,hp,recov⟩ := trim_labels (μ := μ) F
  let c := q ∘ F
  have mc : Measurable c :=
    (measurable_of_finite q).comp (measurable_pi_lambda _ mf)
  have step (i : ι) : ∃ σ : Equiv.Perm (Fin n), ∀ᵐ x ∂μ, c (U i x) = σ (c x) := by
    apply permutation_action (mp i) c mc hp (fun a => q (fun j => p i j (r a j)))
    filter_upwards [recov,ae_all_iff.mpr (act i)] with x hx he
    change q (F (U i x)) = q (fun j => p i j (r (q (F x)) j))
    rw [hx]
    exact congrArg q (funext he)
  choose σ perm using step
  refine ⟨n,c,σ,mc,hp,perm,?_⟩
  intro i s ms hs
  obtain ⟨d,hd⟩ := gen i s ms hs
  refine ⟨(fun a => r a i) ⁻¹' d,hd.trans ?_⟩
  filter_upwards [recov] with x hx
  change (f i x ∈ d) = (r (q (F x)) i ∈ d)
  rw [hx]

end Dynamics.JointRotation.Cells
