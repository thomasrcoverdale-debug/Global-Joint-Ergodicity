import Dynamics.SevenSyncPush
import Dynamics.SevenOrbitSelector

/-! # Time commutes with matching on the countable label space

The target after moving the source is determined by uniqueness of
a completed row. All statements are simultaneous in the labels.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1900

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
  {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {P : U → U} {T : Y ≃ᵐ Y} {R : Q → Q} {q q' : Q}

theorem MatchingRow.moved (r : MatchingRow ρ κ L D E A (fun i => e i q) (ξ q))
    (r' : MatchingRow ρ κ L D E A (fun i => e i q') (ξ q'))
    (pos : 0 < ρ A) (motion : ∀ i, Motion ρ κ L D E (e i q) (P (e i q)) T)
    (link : ∀ i, e i q' = P (e i q))
    (joint : MeasurePreserving (fun y i => T (y i)) (ξ q) (ξ q')) :
    let σ := timeLabel ρ κ L D E A P T
    (∀ i, ∃ f : Fibre ρ D E A (e i q) ≃ Fibre ρ D E A (e i q'),
      ∀ n, σ (e i q,n.val) = (e i q',(f n).val)) ∧
    ∀ i j n, eligible ρ D E A (e i q) n →
      target ρ ξ e L D E A i j (q',(σ (e i q,n)).2) = σ (target ρ ξ e L D E A i j (q,n)) := by
  constructor
  · intro i
    rw [link i]
    exact (motion i).label_bijection pos
  intro i j n hn
  let w := selection ρ ξ e L D E A i n q
  let v := fun k => timeIndex ρ κ L D E A P T (w k) (e k q)
  have ow := r.selected i ⟨n,hn⟩
  have lines (k : I) : eligible ρ D E A (P (e k q)) (v k) ∧
      LineEq (κ (e k q)) (fun x => symbol L (v k) (T x)) (symbol L (w k)) :=
    (motion k).index_line pos (ow.2.1 k)
  have hv : Assignment ρ L D E A (fun k => e k q') (ξ q') v := by
    refine r'.push_assignment joint ?_ ow.2 ?_ (fun k => (lines k).2)
    · intro k
      rw [link k]
      exact (motion k).map
    · intro k
      rw [link k]
      exact (lines k).1
  have eq : timeIndex ρ κ L D E A P T n (e i q) = v i :=
    congrArg (fun l => timeIndex ρ κ L D E A P T l (e i q)) ow.1.symm
  have ov := r'.selected i ⟨_,eq.symm ▸ hv.1 i⟩
  exact Prod.ext (link j) (congrFun (r'.unique ov.2 hv i (ov.1.trans eq)) j)

theorem FixedBase.time_matching
    [Countable N] [StandardBorelSpace U] [StandardBorelSpace Q]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
    {S : Set (Set (N × U))} [Countable S] {B : S → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E) (part : ProfilePartition ν ρ D E S B)
    (pos : 0 < ρ A) (motion : ∀ᵐ t ∂ν, Motion ρ κ L D E t (P t) T)
    (keep : ∀ᵐ b ∂ρ, MeasurePreserving R (π b) (π b))
    (timed : ∀ᵐ q ∂ρ, (∀ i, e i (R q) = P (e i q)) ∧
      MeasurePreserving (fun y i => T (y i)) (ξ q) (ξ (R q))) :
    let σ := timeLabel ρ κ L D E A P T
    ∀ᵐ b ∂ρ, b ∈ A → ∀ᵐ q ∂π b,
      (∀ i, ∃ f : Fibre ρ D E A (e i q) ≃ Fibre ρ D E A (e i (R q)),
        ∀ n, σ (e i q,n.val) = (e i (R q),(f n).val)) ∧
      ∀ i j n, eligible ρ D E A (e i q) n →
        target ρ ξ e L D E A i j (R q,(σ (e i q,n)).2) = σ (target ρ ξ e L D E A i j (q,n)) := by
  dsimp only
  filter_upwards [h.side,keep,h.matching_rows part A,fibre_transfer h.glob timed]
    with b side hb rows ht ab
  filter_upwards [rows ab,hb.quasiMeasurePreserving.ae (rows ab),ht,
    ae_all_iff.mpr fun i => (side i).quasiMeasurePreserving.ae motion] with q r r' hq hm
  exact r.moved r' pos hm hq.1 hq.2

end Dynamics.JointRotation.Join.Profiles
