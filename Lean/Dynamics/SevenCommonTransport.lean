import Dynamics.SevenCommonSetting

/-! # The criterion's line representatives and moving labels

An additive transport that intertwines the names and the actual lines
on the positive global event yields the full single-slot certificate.
The refined section is only used where its coefficient is nonzero. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.GroupField
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {pos : 0 < ρ A} (b : GroupField ν ρ κ L D E A pos)
    {J H Z : Type} {t s : U} [AddCommGroup Z] [AddAction Z H]

def Travel (ρ : Measure Q) (κ : Kernel U Y) [IsMarkovKernel κ]
    (L : N → Y → ℂ) (D : N → Set U) (E : N → I → U → Set Q)
    (A : Set Q) (pos : 0 < ρ A) (name : U → Option N → H)
    (t s : U) (R : Y ≃ᵐ Y) (z : Z) : Prop :=
  ∃ (g : LocalSystem ρ κ L D E t) (g' : LocalSystem ρ κ L D E s),
    letI := g.group pos
    letI := g'.group pos
    MeasurePreserving R (κ t) (κ s) ∧ ∃ a : Fibre ρ D E A t ≃+ Fibre ρ D E A s, ∀ l,
      name s (a l).val = z +ᵥ name t l.val ∧
      LineEq (κ t) (fun x => symbol L (a l).val (R x)) (symbol L l.val)

theorem move {R : Y ≃ᵐ Y} {z : Z} {name : U → Option N → H}
    (ht : t ∈ b.core) (hs : s ∈ b.core) (h : Travel ρ κ L D E A pos name t s R z) :
    MeasurePreserving R (κ t) (κ s) ∧ ∃ e : (b.fibre t).G ≃+ (b.fibre s).G, ∀ l,
      b.names name s (e l) = z +ᵥ b.names name t l ∧
      LineEq (κ t) (fun x => b.rep s (e l) (R x)) (b.rep t l) := by
  obtain ⟨g,g',mp,a,ha⟩ := h
  obtain ⟨e,he⟩ := b.lift ht hs g g' a
  refine ⟨mp,e,fun l => ?_⟩
  unfold names rep
  rw [he]
  exact ha _

theorem laws (ht : t ∈ b.core) :
    (∀ l m, LineEq (κ t) (fun y => b.rep t l y * b.rep t m y) (b.rep t (l+m))) ∧
    (∀ l, l ≠ 0 → (∫ y, b.rep t l y ∂κ t) = 0) := by
  obtain ⟨g,e,he⟩ := b.good t ht
  letI := g.group pos
  constructor
  · intro l m
    unfold rep
    rw [← he,← he,← he,map_add]
    exact g.add_line pos (e l) (e m)
  · intro l ne
    unfold rep
    rw [← he]
    exact g.center pos _ ((map_ne_zero_iff e e.injective).mpr ne)

variable [MetricSpace H] [Nonempty H] [IsIsometricVAdd Z H]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q} [Nonempty I]
    (part : ProfilePartition ν ρ D E S P) (name : U → Option N → H)
    (i : J) (T : J → ℤ → U → U) (shift : J → ℤ →+ Z)
    (v : J → Option (N × S)) (inc : ∀ j, A ≤ᵐ[ρ] commonDomain N P (v j))
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {W : I → N → Set Q} {u : Y → U} {R : J → ℤ → Y ≃ᵐ Y}

def transport [Countable J] (h : FixedBase ν ρ κ ξ e K π L D W E)
    (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t) (f : J → Y → ℂ)
    (zero : ∀ j y, R j 0 y = y) (pres : ∀ j n, MeasurePreserving (T j n) ν ν)
    (travel : ∀ᵐ t ∂ν, ∀ j n, Travel ρ κ L D E A pos name t (T j n t) (R j n) (shift j n)) :
    FibreTransport (b.setting part name i T shift v inc) ν κ u
      (fun j => commonSection u L ρ D E S (v j)) f R where
  read := read
  rep := b.rep
  pick j t := (b.fibre t).encode (part.pick (v j) (inc j) t)
  meas t l := by
    unfold rep
    cases ((b.fibre t).decode l).val with
    | none => exact measurable_const
    | some n => exact (h.orth.bm (Classical.arbitrary I) (some n)).1
  bnd t l y := by
    unfold rep
    cases ((b.fibre t).decode l).val with
    | none => exact norm_one.le
    | some n => exact (h.unit n y).le
  unit := by
    filter_upwards with t
    change ∀ᵐ y ∂κ t, b.rep t 0 y = 1
    unfold rep
    rw [(b.fibre t).zero]
    exact ae_of_all _ (fun _ => rfl)
  mul := by
    filter_upwards [b.full] with t ht l m
    obtain ⟨c,_,hc⟩ := (b.laws ht).1 l m
    exact ⟨c,hc⟩
  center := b.full.mono fun _ ht => (b.laws ht).2
  zero := zero
  selected := by
    filter_upwards [b.full,read] with t ht hr j nz
    let l := part.pick (v j) (inc j) t
    change name t l.val = b.names name t ((b.fibre t).encode l) ∧
      LineEq (κ t) (commonSection u L ρ D E S (v j)) (b.rep t ((b.fibre t).encode l))
    unfold names rep
    rw [b.right ht l]
    exact ⟨rfl,LineEq.of_ae (part.pick_rep hr _ _ nz)⟩
  move := by
    have full : ∀ᵐ t ∂ν, ∀ j n, T j n t ∈ b.core := ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun n => (pres j n).quasiMeasurePreserving.ae b.full
    filter_upwards [b.full,full,travel] with t ht hs ht' j n
    exact b.move ht (hs j n) (ht' j n)

end Dynamics.JointRotation.Join.Profiles.GroupField
