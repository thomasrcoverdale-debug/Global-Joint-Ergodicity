import Dynamics.SixthFixedPartnerActual
import Dynamics.SixthLocalEvent
import Dynamics.PlusConditional

/-! # Recovering exact-line appearances from binary local occurrence
The appearance event itself need not have a chosen measurable description.
Use the measurable enumeration both at the sampled point and inside its
conditional law before applying binary recovery. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {I : Type} {S : Scheme} {D : Layout S I} (a : Axis D) (B : Obj D)
    {N : Type} {L : N → (B.val.base.L 0).X → ℂ}

theorem decoded (card : 3 ≤ Fintype.card D.support)
    (ml : ∀ n, Measurable (L n)) (ul : ∀ n x, ‖L n x‖ = 1)
    (i : D.support) (n : N) :
    ∀ᵐ y ∂(B.val.base.L 1).μ,
      let p := a.localOccurrence B i (L n) y
      (p = 0 ∨ p = 1) →
        (Appears (joint B 0 y) i (localCell B 0 i y) (L n) ↔ p = 1) := by
  have reg := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  obtain ⟨E,mE,hE⟩ := exists_local_events card reg ml ul
  have hh := a.localInfo_le B 0 i
  have same := keep_code hh (measurable_const (a := true)) hE
  filter_upwards [hE,same,conditional_binary (μ := (B.val.base.L 1).μ) hh (mE i n)]
    with y he hy hb
  have eq : condExpKernel (B.val.base.L 1).μ (a.localInfo B 0 i) y (E i n) =
      a.localOccurrence B i (L n) y := by
    apply measure_congr
    filter_upwards [hy] with z hz
    exact propext (hz.2 i n)
  dsimp only
  rw [← eq,← he i n]
  exact hb

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
