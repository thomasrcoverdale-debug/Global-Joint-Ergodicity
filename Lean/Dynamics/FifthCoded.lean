import Dynamics.FifthColumnLaw
import Dynamics.FifthObstacles

/-! # Countable parameters for the same conditional signal -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse.Ordered
theorem lift_ae_on_code {Y U : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [StandardBorelSpace U] {ν : Measure Y} [IsProbabilityMeasure ν]
    {d : Y → U} {P : U → Prop} (hd : Measurable d) (h : ∀ᵐ y ∂ν, P (d y)) :
    ∀ᵐ u ∂ν.map d, P u := by
  haveI : Nonempty Y := ⟨h.exists.choose⟩
  have h' : ∀ᵐ y ∂cells ν d ∘ₘ ν.map d, P (d y) := by rw [← cells.mixture hd]; exact h
  filter_upwards [Measure.ae_ae_of_ae_comp h',cells.read (η := ν) hd] with u hu r
  obtain ⟨y,hy,he⟩ := (hu.and r).exists
  exact he ▸ hy

namespace Obstruction
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1536
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
  {f : Slots ι → Model U o.R → ℂ}

/-- The two stages of (11) for the precise code used in the signal. -/
def Comparison (d : (B.val.base.L 1).X → ℕ → Bool) : Prop :=
  ∀ c ∈ o.s, ∀ J : Finset (Slots ι), J ⊂ o.s → ∀ full : Bool,
    (∀ j, Plane.Shared.Stable (B.val.base.L 2).μ (Axis.commonLabel B 0)
        (A.axis.detail B 0 c full) ((B.val.label 0).comap (A.axis.meet B 0 c j))) ∧
    ∀ᵐ x ∂(B.val.base.L 2).μ,
      (condExpKernel (B.val.base.L 2).μ
        (Axis.commonLabel B 0 ⊔ A.axis.detail B 0 c full) x).map
          (fun z (j : J) => d (B.val.base.face (A.layout.last 1 j) z)) =
      Measure.pi (fun j : J =>
        (condExpKernel (B.val.base.L 1).μ (A.axis.localInfo B 0 c)
          (B.val.base.face (A.layout.last 1 j) x)).map d)

/-- Exact marginal and joint laws, over a single code chosen before
the extraction of any exact product. -/
def CodedFamily (f : Slots ι → Model U o.R → ℂ) : Prop :=
  ∃ (d : (B.val.base.L 1).X → ℕ → Bool)
    (ξ : Kernel (ℕ → Bool) (o.s → (B.val.base.L 0).X))
    (η : o.s → Kernel (ℕ → Bool) (B.val.base.L 0).X)
    (_ : IsMarkovKernel ξ) (_ : ∀ j, IsMarkovKernel (η j)),
    FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d ∧ Comparison A B d ∧
    (∀ᵐ x ∂(B.val.base.L 1).μ, ξ (d x) = joint B 0 x ∧ ∀ j, η j (d x) = localCell B 0 j x) ∧
    (∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q ∧
      (∫ y, liftedTest A B f o.markedSlot y ∂η o.markedSlot q) = 0) ∧
    (∃ᶠ q in ae ((B.val.base.L 1).μ.map d),
      (∫ y, ∏ j, liftedTest A B f j (y j) ∂ξ q) ≠ 0) ∧
    (Detected ((B.val.base.L 1).μ.map d) ξ η (liftedTest A B f) o.markedSlot ∨
      Invisible ((B.val.base.L 1).μ.map d) ξ η (liftedTest A B f) o.markedSlot)

theorem Marked.coded_family (h : o.Marked o.index f)
    (gen : A.gen = modelTime U o.R o.index) (sat : Rich A.layout B) : CodedFamily A B f := by
  haveI : Nonempty (B.val.base.L 1).X :=
    ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  have reg := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  obtain ⟨d,hd⟩ := exists_factorCode (B.val.base.L 1).μ (B.val.base.L 1).sub
  have md := hd.measurable.mono hd.le le_rfl
  let κ := cells (B.val.base.L 1).μ d
  let ξ : Kernel (ℕ → Bool) (o.s → (B.val.base.L 0).X) := κ.map (slots B 0)
  haveI : IsMarkovKernel ξ := Kernel.IsMarkovKernel.map _ (slots_meas B 0)
  let η := fun j : o.s => ξ.map (fun y => y j)
  haveI : ∀ j, IsMarkovKernel (η j) := fun j => Kernel.IsMarkovKernel.map _ (measurable_pi_apply j)
  have eq : ∀ᵐ x ∂(B.val.base.L 1).μ,
      ξ (d x) = joint B 0 x ∧ ∀ j, η j (d x) = localCell B 0 j x := by
    filter_upwards [hd.cells_eq,reg] with x hx hr
    have e : ξ (d x) = joint B 0 x := by
      refine (Kernel.map_apply κ (slots_meas B 0) (d x)).trans ?_
      exact (congrArg (fun ν => Measure.map (slots B 0) ν) hx).trans (joint_map B 0 x).symm
    refine ⟨e,fun j => ?_⟩
    rw [show η j = ξ.map (fun y => y j) from rfl,Kernel.map_apply ξ (f := fun y : o.s → (B.val.base.L 0).X => y j) (measurable_pi_apply j),e]
    exact (hr.1 j).map_eq
  have good : ∀ᵐ q ∂(B.val.base.L 1).μ.map d,
      AllProper ξ η q ∧ (∫ y, liftedTest A B f o.markedSlot y ∂η o.markedSlot q) = 0 := by
    apply lift_ae_on_code md
    filter_upwards [eq,reg,h.conditional_center A B gen] with x e r c
    refine ⟨⟨fun j => ?_,fun t ht => ?_⟩,?_⟩
    · rw [e.1,e.2]
      exact r.1 j
    · simp_rw [e.1,e.2]
      exact r.2 t ht
    · rw [e.2]
      exact c
  have comp : Comparison A B d := by
    intro c hc J hj full
    exact A.axis.column_law B 0 c J sat A.closed (A.legal_empty hc) hj full d hd.measurable
  refine ⟨d,ξ,η,inferInstance,inferInstance,hd,comp,eq,good,?_,
    alternative_on_cells card o.markedSlot (h.lifted_bm A B) (good.mono fun _ hq => hq.1)⟩
  intro bad
  apply h.response_positive A B
  filter_upwards [eq,ae_of_ae_map md.aemeasurable bad] with x ex hzero
  unfold response
  rw [← ex.1]
  exact hzero

end Obstruction
end Dynamics.JointRotation.Join

