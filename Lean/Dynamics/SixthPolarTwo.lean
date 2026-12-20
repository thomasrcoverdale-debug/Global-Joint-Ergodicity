import Dynamics.SixthUngroupBlocks
import Dynamics.SixthPolarFirst
import Dynamics.SixthAuditDrop

/-! # Two blocks as a dependent tuple -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane.Cut
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
open Join

variable {Ω I J R : Type} [MeasurableSpace Ω] [MeasurableSpace I]
  [MeasurableSpace J] [MeasurableSpace R]
  {x : Ω → I} {y : Ω → J} {ν : Measure Ω} {z : Ω → R} {τ : Measure R}

def Two (I J : Type) : Bool → Type
  | false => I
  | true => J

instance instTwo (I J : Type) [MeasurableSpace I] [MeasurableSpace J] :
    ∀ b, MeasurableSpace (Two I J b)
  | false => (inferInstance : MeasurableSpace I)
  | true => (inferInstance : MeasurableSpace J)

def pack (x : Ω → I) (y : Ω → J) (w : Ω) : (b : Bool) → Two I J b
  | false => x w
  | true => y w

theorem pack_meas (hx : Measurable x) (hy : Measurable y) :
    Measurable (pack x y) := by
  apply measurable_pi_lambda
  intro b
  cases b
  · exact hx
  · exact hy

def last (w : ∀ b, Two I J b) : J := w true

omit [MeasurableSpace I] [MeasurableSpace J] in
theorem last_other (a b : ∀ k, Two I J k) (h : ∀ k, k ≠ false → a k = b k) :
    last a = last b := h true (by decide)

theorem last_meas : Measurable (last (I := I) (J := J)) :=
  by
    change Measurable (fun w : ∀ k, Two I J k => w true)
    exact measurable_pi_apply true

theorem pack_split [Nonempty I] :
    splitLines ν z (pack x y) (cellValue (μ := τ)) false = blockSplit ν z x y (τ := τ) := by
  ext v
  constructor
  · rintro ⟨_,uv,f,g,mf,uf,mg,ug,ig,e⟩
    let a : I := Classical.arbitrary I
    let fill : J → ∀ k, Two I J k := pack (fun _ => a) id
    have hm : Measurable fill := pack_meas measurable_const measurable_id
    refine ⟨uv,f,g ∘ fill,mf,uf,mg.comp hm,fun _ => ug _,?_⟩
    filter_upwards [e] with w hw
    have ew : g (pack x y w) = g (fill (y w)) := by
      apply ig
      intro b hb
      cases b
      · exact (hb rfl).elim
      · rfl
    exact hw.trans (congrArg (f (x w) * ·) ew)
  · rintro ⟨uv,f,g,mf,uf,mg,ug,e⟩
    refine ⟨cellValue_measurable v,uv,f,g ∘ last,mf,uf,mg.comp last_meas,fun _ => ug _,?_,e⟩
    exact fun a b h => congrArg g (last_other a b h)

end Dynamics.JointRotation.Plane.Cut
