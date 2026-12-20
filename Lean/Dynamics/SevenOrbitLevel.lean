import Dynamics.SevenOrbit
import Dynamics.SixthTransportLayouts

/-! # Actual time arrows on the saturated extension -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1600
variable {I Γ : Type} [Group Γ] {A : Ground I Γ} {T : A.Tests}
    (B : Obj (A.layout T)) (n : ℕ)

theorem Cut.time_comp (i : ℕ) :
    (Cut.identity (I := I) i).comp (Cut.identity i) = Cut.identity i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Cut.keep ih

def timeArrow (g : Γ) : (B.val.base.L n).X → (B.val.base.L n).X :=
  B.val.base.face (i := n) (j := n) (Cut.identity n,g)

theorem timeArrow_one (x) : timeArrow B n 1 x = x := B.val.base.refl _ x

theorem timeArrow_mul (g h : Γ) (x) :
    timeArrow B n (g*h) x = timeArrow B n g (timeArrow B n h x) := by
  have he := B.val.base.compose (i := n) (j := n) (k := n)
    (Cut.identity n,h) (Cut.identity n,g) x
  change B.val.base.face (i := n) (j := n)
    ((Cut.identity n).comp (Cut.identity n),g*h) x = _ at he
  rw [Cut.time_comp] at he
  exact he

theorem timeArrow_pres (g : Γ) :
    MeasurePreserving (timeArrow B n g) (B.val.base.L n).μ (B.val.base.L n).μ :=
  B.val.base.preserve _

theorem timeArrow_field (g : Γ) :
    Measurable[(B.val.base.L n).H,(B.val.base.L n).H] (timeArrow B n g) :=
  Measurable.of_comap_le (B.property.restrictParam (i := n) (j := n) (Cut.identity n,g))

def timeEquiv (g : Γ) : (B.val.base.L n).X ≃ᵐ (B.val.base.L n).X where
  toFun := timeArrow B n g
  invFun := timeArrow B n g⁻¹
  left_inv x := by rw [← timeArrow_mul,inv_mul_cancel,timeArrow_one]
  right_inv x := by rw [← timeArrow_mul,mul_inv_cancel,timeArrow_one]
  measurable_toFun := (timeArrow_pres B n g).measurable
  measurable_invFun := (timeArrow_pres B n g⁻¹).measurable

theorem timeArrow_global (g : Γ) :
    ∀ᵐ w ∂(B.val.base.L n).μ, MeasurePreserving (timeArrow B n g)
      (condExpKernel (B.val.base.L n).μ (B.val.label n) w)
      (condExpKernel (B.val.base.L n).μ (B.val.label n) w) := by
  let f : A.diagram.edge n n := (Cut.identity n,g)
  filter_upwards [level_face B f] with w hw
  have e := level_agrees B f (A.diagram.id n) (by rfl) w
  rw [B.val.base.refl] at e
  exact ⟨hw.measurable,hw.map_eq.trans e⟩

theorem timeArrow_slots (g : Γ) (q : (B.val.base.L 1).X) (j : (A.layout T).support) :
    slots B 0 (timeArrow B 1 g q) j = timeArrow B 0 g (slots B 0 q j) := by
  have ea := B.val.base.compose (i := 1) (j := 1) (k := 0)
    (Cut.identity 1,g) ((A.layout T).last 0 j) q
  have eb := B.val.base.compose (i := 1) (j := 0) (k := 0)
    ((A.layout T).last 0 j) (Cut.identity 0,g) q
  refine ea.symm.trans (Eq.trans ?_ eb)
  change B.val.base.face (i := 1) (j := 0) (.fix .nil j.val,1*g) q =
    B.val.base.face (i := 1) (j := 0) (.fix .nil j.val,g*1) q
  rw [one_mul,mul_one]

variable [Countable Γ]
theorem coded_time {d : (B.val.base.L n).X → ℕ → Bool}
    (hd : FactorCode (B.val.base.L n).μ (B.val.base.L n).H d) :
    ∃ P : Γ →* Equiv.Perm (ℕ → Bool), (∀ g, Measurable ⇑(P g)) ∧
      ∀ᵐ y ∂(B.val.base.L n).μ, ∀ g, d (timeArrow B n g y) = P g (d y) :=
  Orbit.realize hd (timeArrow B n) (timeArrow_one B n) (timeArrow_mul B n)
    (timeArrow_pres B n) (timeArrow_field B n)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
