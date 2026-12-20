import Dynamics.JoinTower

/-! Simultaneous saturation for all the listed conditioning fields.
The proof is conditional only on the structural closure and separability
of the class of extensions. It constructs the optimizing tower itself. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Family

universe u v
variable {D : Family.{u,v}} {x : ℕ → D.State}
  {e : ∀ n, D.Arrow (x n).a (x (n+1)).a}
  (steps : ∀ n, D.Step n (x n) (x (n+1)) (e n))
  (L : D.Cone (fun n => (x n).a) e)

include steps in
theorem history_pull (i k j n : ℕ) (hi : i ≤ n) :
    (D.link (L.leg n) k).pull ((x n).history i k j) =
      (D.link (L.leg i) k).pull ((x i).history i k j) := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [(steps n).1 i hn k j,L.agree,ih]

include steps in
theorem no_gain {c : D.Obj} (f : D.Arrow L.apex c) (i k j : ℕ) :
    let y := (D.link (L.leg i) k).pull ((x i).history i k j)
    energy ((D.link f k).pull y) ≤ energy y := by
  intro y
  by_contra! h
  obtain ⟨n,hi,hr,he⟩ := recurs i k j _ (sub_pos.mpr h)
  let Compare (p : ℕ × ℕ × ℕ) : Prop :=
    energy ((D.link (D.comp (L.leg n) f) p.2.1).pull ((x n).history p.1 p.2.1 p.2.2)) ≤
      energy ((D.link (e n) p.2.1).pull ((x n).history p.1 p.2.1 p.2.2)) + roundCost n
  have better : Compare (agenda n) := (steps n).2.2 c (D.comp (L.leg n) f)
  rw [hr] at better
  dsimp only [Compare] at better
  rw [D.composite,history_pull steps L i k j n hi] at better
  have mono := (D.link (L.leg (n+1)) k).mono
    ((D.link (e n) k).pull ((x n).history i k j))
  rw [L.agree,history_pull steps L _ _ _ _ hi] at mono
  have bad := better.trans (add_le_add_right mono (roundCost n))
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp he)) bad

include steps in
theorem saturation_of_path (a : D.Obj) (hzero : x 0 = D.start a) :
    D.Saturated L.apex := by
  have init (i : ℕ) : ∀ k j, (x i).history i k j = D.test (x i).a k j := by
    cases i with
    | zero => rw [hzero]; exact fun _ _ => rfl
    | succ n => exact (steps n).2.1
  intro c f k y
  let P (z : Space (D.level L.apex k)) :=
    proj (D.level c k) ((D.link f k).pull z) =
      (D.link f k).pull (proj (D.level L.apex k) z)
  have closed : IsClosed {z | P z} := isClosed_eq
    ((proj _).continuous.comp (D.link f k).pull.continuous)
    ((D.link f k).pull.continuous.comp (proj _).continuous)
  refine (L.cylinders k).induction (P := P) ?_ closed y
  rintro _ ⟨i,z,rfl⟩
  refine (D.dense (x i).a k).induction_on
    (p := fun w => P ((D.link (L.leg i) k).pull w)) z
    (closed.preimage (D.link (L.leg i) k).pull.continuous) ?_
  intro j
  rw [← init i k j]
  exact (D.link f k).rigid (no_gain steps L f i k j)

/-- Equation (10) for all L² tests on every level and every further
extension, in a class admitting compatible countable inverse limits
with dense cylinder tests. -/
theorem simultaneous (D : Family.{u,v}) (limits : D.Closed) (a : D.Obj) :
    ∃ b, Nonempty (D.Arrow a b) ∧ D.Saturated b := by
  obtain ⟨x,e,hzero,steps⟩ := D.path a
  obtain ⟨L⟩ := limits (fun n => (x n).a) e
  have edge : D.Arrow (x 0).a L.apex := L.leg 0
  rw [hzero] at edge
  exact ⟨L.apex,⟨edge⟩,saturation_of_path steps L a hzero⟩

end Dynamics.JointRotation.Join.Saturation.Family
