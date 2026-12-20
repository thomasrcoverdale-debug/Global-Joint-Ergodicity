import Dynamics.JRotation
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Character model of the dual of a countable additive group

The dual is the closed subgroup of the product of circles cut out by the
addition equations. It has the inherited topology and Borel probability
measure. Precomposition gives the point transformations. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600

def dual (R : Type) [AddCommGroup R] : Subgroup (R → Circle) where
  carrier := {x | ∀ a b, x (a+b) = x a * x b}
  one_mem' := fun _ _ => (one_mul _).symm
  mul_mem' := by
    intro x y hx hy a b
    simp only [Pi.mul_apply,hx a b,hy a b]
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    intro x hx a b
    simp only [Pi.inv_apply,hx a b,mul_inv_rev,mul_comm]

variable (R : Type) [AddCommGroup R]

instance : CompactSpace (dual R) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {x : R → Circle | ∀ a b, x (a+b) = x a * x b}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))

instance : MeasurableSpace (dual R) := borel _
instance : BorelSpace (dual R) := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts (dual R) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by rw [interior_univ]; exact Set.univ_nonempty⟩

def haar : Measure (dual R) := Measure.haarMeasure (whole R)

instance : (haar R).IsHaarMeasure := by unfold haar; infer_instance

instance : IsProbabilityMeasure (haar R) := ⟨Measure.haarMeasure_self (K₀ := whole R)⟩

variable {R}

def pre (f : AddAut R) : dual R →* dual R where
  toFun x := ⟨x.val ∘ f,fun i j => by simp only [Function.comp_apply,map_add,x.property _ _]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def pull (f : AddAut R) : Equiv.Perm (dual R) where
  toFun := pre f
  invFun := pre f⁻¹
  left_inv x := Subtype.ext (funext (fun a => congrArg x.val (f.apply_symm_apply a)))
  right_inv x := Subtype.ext (funext (fun a => congrArg x.val (f.symm_apply_apply a)))

theorem pull_cont (f : AddAut R) : Continuous (pull f) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : dual R => (fun i : R => x.val (f i)))
  exact continuous_pi fun i => (continuous_apply (f i)).comp continuous_subtype_val

theorem pull_one : pull (1 : AddAut R) = 1 := rfl
theorem pull_inv (f : AddAut R) : pull f⁻¹ = (pull f)⁻¹ := rfl
theorem pull_mul (f g : AddAut R) : pull (f*g) = pull g * pull f := rfl

theorem pull_commute {f g : AddAut R} (h : Commute f g) : Commute (pull f) (pull g) := by
  change pull f * pull g = pull g * pull f
  rw [← pull_mul,← pull_mul,h.eq]

theorem pull_pres (f : AddAut R) : MeasurePreserving (pull f) (haar R) (haar R) := by
  have hm : Measurable (pull f) := (pull_cont f).measurable
  haveI : IsProbabilityMeasure ((haar R).map (pull f)) := isProbabilityMeasure_map hm.aemeasurable
  haveI : ((haar R).map (pull f)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure (haar R) (pre f) (pull_cont f) (pull f).surjective
  exact ⟨hm, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

def ev (a : R) (x : dual R) : ℂ := x.val a

theorem ev_cont (a : R) : Continuous (ev a) :=
  (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp
    ((continuous_apply a).comp continuous_subtype_val)

theorem ev_add (a b : R) (x : dual R) : ev (a+b) x = ev a x * ev b x := by
  unfold ev
  rw [x.property a b,Circle.coe_mul]

theorem ev_zero (x : dual R) : ev 0 x = 1 := by
  have e := x.property 0 0
  rw [add_zero] at e
  have a : x.val 0 = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
  exact Circle.coe_eq_one.mpr a

theorem ev_norm (a : R) (x : dual R) : ‖ev a x‖ = 1 := Circle.norm_coe _

theorem ev_neg (a : R) (x : dual R) : ev (-a) x = star (ev a x) := by
  have e : x.val (-a) = (x.val a)⁻¹ := by
    apply mul_left_cancel (a := x.val a)
    rw [mul_inv_cancel,← x.property a (-a),add_neg_cancel]
    exact Circle.coe_eq_one.mp (ev_zero x)
  unfold ev
  rw [e,Circle.coe_inv_eq_conj]
  rfl

theorem ev_pow (f : AddAut R) (a : R) (k : ℕ) (x : dual R) :
    ev a ((pull f ^ k) x) = ev ((f ^ k) a) x := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ,Equiv.Perm.mul_apply]
    exact ih (f a)

def Separates (R : Type) [AddCommGroup R] : Prop :=
  ∀ a : R, a ≠ 0 → ∃ x : R → Circle, (∀ i j, x (i+j) = x i * x j) ∧ x a ≠ 1

theorem ev_integral (sep : Separates R) (a : R) :
    (∫ x, ev a x ∂haar R) = if a = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h,ev_zero]
  obtain ⟨x,hx,ne⟩ := sep a h
  exact JointRotation.character_zero (haar R) ⟨x,hx⟩ a ne

end Dynamics.ThreeDot
