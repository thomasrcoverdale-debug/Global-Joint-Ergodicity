import Dynamics.JoinEnergy

/-! Scheduling the simultaneous saturation construction. The objects and
their extensions may have different underlying measure spaces. A field
index records both a level and the type of conditioning on that level. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation

universe u v

/-- The structure used from a class of extensions. Parallel arrows are
permitted. Pullbacks of tests must respect the composition of arrows. -/
structure Family where
  Obj : Type u
  level : Obj → ℕ → Level
  Arrow : Obj → Obj → Type v
  link : ∀ {a b}, Arrow a b → ∀ k, Link (level a k) (level b k)
  id : ∀ a, Arrow a a
  comp : ∀ {a b c}, Arrow a b → Arrow b c → Arrow a c
  composite : ∀ {a b c} (e : Arrow a b) (f : Arrow b c) (k : ℕ) (x : Space (level a k)),
    (link (comp e f) k).pull x = (link f k).pull ((link e k).pull x)
  test : ∀ a k, ℕ → Space (level a k)
  dense : ∀ a k, DenseRange (test a k)

namespace Family
variable (D : Family.{u,v})

/-- The analytic properties required of an inverse limit of extensions.
The union of the pulled-back level spaces must be dense in the limit. -/
structure Cone (A : ℕ → D.Obj) (e : ∀ n, D.Arrow (A n) (A (n+1))) where
  apex : D.Obj
  leg : ∀ n, D.Arrow (A n) apex
  agree : ∀ n k x, (D.link (leg (n+1)) k).pull ((D.link (e n) k).pull x) =
    (D.link (leg n) k).pull x
  cylinders : ∀ k, Dense {x : Space (D.level apex k) |
    ∃ n y, (D.link (leg n) k).pull y = x}

def Closed : Prop :=
  ∀ (A : ℕ → D.Obj) (e : ∀ n, D.Arrow (A n) (A (n+1))), Nonempty (D.Cone A e)

def Saturated (b : D.Obj) : Prop :=
  ∀ {c} (e : D.Arrow b c) (k : ℕ) (x : Space (D.level b k)),
    proj (D.level c k) ((D.link e k).pull x) =
      (D.link e k).pull (proj (D.level b k) x)

/-- Every individual energy can be made arbitrarily close to the
supremum among all continuations from the present object. -/
theorem improve (a : D.Obj) (k : ℕ) (x : Space (D.level a k)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : D.Obj) (e : D.Arrow a b), ∀ (c : D.Obj) (f : D.Arrow a c),
      energy ((D.link f k).pull x) ≤ energy ((D.link e k).pull x) + ε := by
  let S := {r : ℝ | ∃ (b : D.Obj) (e : D.Arrow a b), energy ((D.link e k).pull x) = r}
  have hb : BddAbove S := by
    refine ⟨‖x‖ ^ 2,?_⟩
    rintro r ⟨b,e,rfl⟩
    exact (energy_le _).trans_eq (by rw [LinearIsometry.norm_map])
  have hne : S.Nonempty := ⟨_,a,D.id a,rfl⟩
  obtain ⟨r,⟨b,e,rfl⟩,he⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  exact ⟨b,e,fun c f => (le_csSup hb ⟨c,f,rfl⟩).trans ((sub_lt_iff_lt_add.mp he).le)⟩

/-- The history stores tests from earlier levels as actual L² classes on
the current object. There is one buffer for each earlier stage. -/
structure State where
  a : D.Obj
  history : ℕ → ∀ k, ℕ → Space (D.level a k)

def start (a : D.Obj) : D.State := ⟨a,fun _ => D.test a⟩

/-- The first, second and third entries are the source stage, the field,
and the test number. The remaining digit makes every task recur. -/
def agenda (n : ℕ) : ℕ × ℕ × ℕ :=
  (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2.unpair.1)

def roundCost (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem recurs (i k j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ n, i ≤ n ∧ agenda n = (i,k,j) ∧ roundCost n < ε := by
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he))
  refine ⟨Nat.pair i (Nat.pair k (Nat.pair j r)),Nat.left_le_pair _ _,by simp [agenda],?_⟩
  exact hr _ ((Nat.right_le_pair _ _).trans
    ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))

def State.chosen (x : D.State) (n : ℕ) : Space (D.level x.a (agenda n).2.1) :=
  x.history (agenda n).1 (agenda n).2.1 (agenda n).2.2

def Step (n : ℕ) (x y : D.State) (e : D.Arrow x.a y.a) : Prop :=
  (∀ i, i ≤ n → ∀ k j, y.history i k j = (D.link e k).pull (x.history i k j)) ∧
  (∀ k j, y.history (n+1) k j = D.test y.a k j) ∧
  ∀ (c : D.Obj) (f : D.Arrow x.a c),
    energy ((D.link f (agenda n).2.1).pull (State.chosen D x n)) ≤
      energy ((D.link e (agenda n).2.1).pull (State.chosen D x n)) + roundCost n

theorem next_step (n : ℕ) (x : D.State) :
    ∃ y : D.State, ∃ e : D.Arrow x.a y.a, D.Step n x y e := by
  obtain ⟨b,e,he⟩ := D.improve x.a (agenda n).2.1 (State.chosen D x n)
    (roundCost n) (by unfold roundCost; positivity)
  let y : D.State := ⟨b,fun i k j =>
    if i ≤ n then (D.link e k).pull (x.history i k j) else D.test b k j⟩
  exact ⟨y,e,fun _ hi _ _ => if_pos hi,fun _ _ => if_neg (Nat.not_succ_le_self _),he⟩

theorem path (a : D.Obj) :
    ∃ (x : ℕ → D.State) (e : ∀ n, D.Arrow (x n).a (x (n+1)).a),
      x 0 = D.start a ∧ ∀ n, D.Step n (x n) (x (n+1)) (e n) := by
  choose F edge h using D.next_step
  let x : ℕ → D.State := Nat.rec (D.start a) F
  exact ⟨x,fun n => edge n (x n),rfl,fun n => h n (x n)⟩

end Family
end Dynamics.JointRotation.Join.Saturation
