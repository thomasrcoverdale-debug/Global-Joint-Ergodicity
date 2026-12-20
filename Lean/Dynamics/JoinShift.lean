import Dynamics.JoinMeasure
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Compact metric coding for arbitrary measurable source spaces.
The coordinates record each test under the actual countable subgroup of
permutations, so shifts respect every relation of the original action. -/

open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {ι X : Type} [Fintype ι] {U : ι → Equiv.Perm X}

def group (U : ι → Equiv.Perm X) : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range U)

instance count_group (U : ι → Equiv.Perm X) : Countable (group U) := by
  let word (w : List (ι × ℤ)) := (w.map (fun p => U p.1 ^ p.2)).prod
  apply Set.Countable.to_subtype
  refine (Set.countable_range word).mono ?_
  intro g hg
  change g ∈ Subgroup.closure (Set.range U) at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[],rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := ih
    exact ⟨(i,1)::w,by simp [word]⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := ih
    exact ⟨(i,-1)::w,by simp [word]⟩

def generator (U : ι → Equiv.Perm X) (i : ι) : group U :=
  ⟨U i,Subgroup.subset_closure (Set.mem_range_self i)⟩

/-- The shift alphabet is a closed disk, with one copy for each
observable and each translate. -/
abbrev Model (U : ι → Equiv.Perm X) (R : ℝ) :=
  Slots ι → group U → Metric.closedBall (0:ℂ) R

variable {R : ℝ}

def shift (g : group U) (y : Model U R) : Model U R := fun i h => y i (h*g)

omit [Fintype ι] in
theorem shift_cont (g : group U) : Continuous (shift (R := R) g) :=
  continuous_pi fun i => continuous_pi fun h =>
    (continuous_apply (h*g)).comp (continuous_apply i)

omit [Fintype ι] in
theorem shift_mul (g h : group U) (y : Model U R) :
    shift (g*h) y = shift g (shift h y) := by
  funext i k
  simp [shift,mul_assoc]

def sensor (j : Slots ι) (y : Model U R) : ℂ := y j 1

omit [Fintype ι] in
theorem sensor_cont (j : Slots ι) : Continuous (sensor (U := U) (R := R) j) :=
  continuous_subtype_val.comp ((continuous_apply 1).comp (continuous_apply j))

def encode (U : ι → Equiv.Perm X) {f : Tests ι X} (hb : ∀ j x, ‖f j x‖ ≤ R)
    (x : X) : Model U R :=
  fun j g => ⟨f j (g.val x), by simpa [Metric.mem_closedBall] using hb j (g.val x)⟩

omit [Fintype ι] in
theorem enc_shift {f : Tests ι X} (hb : ∀ j x, ‖f j x‖ ≤ R) (g : group U) (x : X) :
    encode U hb (g.val x) = shift g (encode U hb x) := rfl

omit [Fintype ι] in
theorem enc_sensor {f : Tests ι X} (hb : ∀ j x, ‖f j x‖ ≤ R) (x : X) (j : Slots ι) :
    sensor j (encode U hb x) = f j x := rfl

variable [MeasurableSpace X] {μ : Measure X}

omit [Fintype ι] in
theorem group_pres (hu : ∀ i, Pres μ (U i)) (g : group U) :
    MeasurePreserving g.val μ μ := by
  obtain ⟨g,hg⟩ := g
  change MeasurePreserving g μ μ
  change g ∈ Subgroup.closure (Set.range U) at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact MeasurePreserving.id _
  | mul_left x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    exact (show MeasurePreserving (U i) μ μ by simpa using hu i 1).comp ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,rfl⟩ := hx
    exact (show MeasurePreserving ⇑(U i)⁻¹ μ μ by simpa using hu i (-1)).comp ih

omit [Fintype ι] in
theorem enc_meas (hu : ∀ i, Pres μ (U i)) {f : Tests ι X}
    (hf : ∀ j, BM (f j)) (hb : ∀ j x, ‖f j x‖ ≤ R) :
    Measurable (encode U hb) :=
  measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun g =>
    ((hf j).1.comp (group_pres hu g).measurable).subtype_mk

theorem uniform_bound {f : Tests ι X} (hf : ∀ j, BM (f j)) :
    ∃ R, ∀ j x, ‖f j x‖ ≤ R := by
  choose B hB hb using fun j => (hf j).2
  exact ⟨∑ j, B j, fun j x => (hb j x).trans
    (single_le_sum (fun j _ => hB j) (mem_univ j))⟩

end Dynamics.JointRotation.Join
