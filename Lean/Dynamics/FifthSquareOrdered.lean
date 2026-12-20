import Dynamics.FifthSquareEdges
import Dynamics.FifthSquareColumns

/-!
# A fixed operator square from a saturated ordered diagram

The same diagram, outside tuple and grouped observations are used at
every full parameter. All conclusions on fibres have a common exceptional
set, independent even of the chosen realizations of the edge kernels.
-/
open MeasureTheory Filter ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Dynamics.JointRotation.Plane.Shared

set_option maxHeartbeats 300000
set_option synthInstance.maxSize 1024

variable {M : Type} {S : Scheme} {D : Layout S M} (a : Axis D) (X : Obj D) (n : ℕ)

/-- A field comparison on the unconditioned diagram. The two alternatives
are the row and column readings. Only the index sets and the inclusions
between observed information fields enter this definition. -/
def Reads (H V O T : MeasurableSpace (X.val.base.L (n+2)).X) : Prop :=
  ∃ P A R : Finset M, H ⊔ O ≤ a.exterior X n P R ∧
    ((Disjoint A P ∧ P ∪ A ⊂ D.support ∧
      V ≤ block (a.slice X (n+1)) A ∧ a.interior X n A R ≤ H ⊔ T) ∨
     (P ⊂ D.support ∧ Disjoint A R ∧ A ∪ R ⊂ D.support ∧
      V ≤ block (column X n) A ∧ block (a.columnBase X n P) A ≤ H ⊔ T))

variable {a X n}
section
variable {H V O T : MeasurableSpace (X.val.base.L (n+2)).X}

theorem Reads.stable (h : a.Reads X n H V O T) (sat : Saturated D X)
    (closed : a.ClosedTests) (sub : T ≤ O) :
    @Stable _ (X.val.base.L (n+2)).m (X.val.base.L (n+2)).μ V (H ⊔ O) (H ⊔ T) := by
  letI : MeasurableSpace (X.val.base.L (n+2)).X := (X.val.base.L (n+2)).m
  obtain ⟨P,A,R,seen,h⟩ := h
  rcases h with ⟨hd,hp,hv,ht⟩ | ⟨hp,hd,ha,hv,ht⟩
  · have step := a.grouped_regression X n P A R sat closed hd hp
    have g := step.trim (a.exterior_le X n P R) seen (sup_le_sup le_rfl sub) ht
    exact fun s hs => g s (hv s hs)
  · have step := a.grouped_columns X n P A R sat closed hp hd ha
    have g := step.trim (a.exterior_le X n P R) seen (sup_le_sup le_rfl sub) ht
    exact fun s hs => g s (hv s hs)

end
section
variable {Q U W Z : Type} [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSpace Z] [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace W]
    [Nonempty (X.val.base.L (n+2)).X] {q : (X.val.base.L (n+2)).X → Q}
    {u : (X.val.base.L (n+2)).X → U} {w : (X.val.base.L (n+2)).X → W} {e : W → Z}

theorem Reads.disintegrate
    (h : a.Reads X n (obs q) (obs u) (obs w) (obs (e ∘ w)))
    (sat : Saturated D X) (closed : a.ClosedTests)
    (hq : Measurable q) (hu : Measurable u) (hw : Measurable w) (he : Measurable e) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q,
      Stable (cells (X.val.base.L (n+2)).μ q b) (obs u) (obs w) (obs (e ∘ w)) :=
  Stable.on_cells hq hu hw he
    (h.stable sat closed (he.comp (Measurable.of_comap_le le_rfl)).comap_le)

variable {B I : Type} [MeasurableSpace B] [MeasurableSpace I] [StandardBorelSpace B]
    {p : (X.val.base.L (n+2)).X → B} {i : B → I}

/-- The common form of the four opposite-entry regressions. -/
theorem Reads.corner
    (h : a.Reads X n (obs q) (obs u) (obs p ⊔ obs w) (obs (i ∘ p) ⊔ obs (e ∘ w)))
    (sat : Saturated D X) (closed : a.ClosedTests)
    (hq : Measurable q) (hu : Measurable u) (hp : Measurable p) (hw : Measurable w)
    (hi : Measurable i) (he : Measurable e) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q,
      Stable (cells (X.val.base.L (n+2)).μ q b) (obs u)
        (obs p ⊔ obs w) (obs (i ∘ p) ⊔ obs (e ∘ w)) := by
  rw [← obs_pair p w,← obs_pair (i ∘ p) (e ∘ w)] at h ⊢
  exact Reads.disintegrate (a := a) (X := X) (n := n) (e := Prod.map i e)
    h sat closed hq hu (hp.prodMk hw) (hi.prodMap he)
end

section Operators
variable {Q B I J C E U V Y Z T W : Type}
  [MeasurableSpace Q] [MeasurableSpace B] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace W]
  [StandardBorelSpace B] [StandardBorelSpace I] [StandardBorelSpace C] [StandardBorelSpace E]
  [StandardBorelSpace U] [StandardBorelSpace W] [Nonempty W]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace T] [Nonempty T] [Nonempty (X.val.base.L (n+2)).X]
  {q : (X.val.base.L (n+2)).X → Q} {p : (X.val.base.L (n+2)).X → B}
  {i : B → I} {j : B → J} {c : B → C} {d : B → E}
  {x : (X.val.base.L (n+2)).X → W} {y : (X.val.base.L (n+2)).X → Y}
  {z : (X.val.base.L (n+2)).X → Z} {t : (X.val.base.L (n+2)).X → T}
  {row : (X.val.base.L (n+2)).X → U} {r : U → V}

/-- The saturated diagram gives an actual operator square on every
typical full-parameter fibre satisfying the ten pair marginals.
All seven observation hypotheses concern unconditioned information
fields. Neither fibre projections nor conditional kernel identities
are assumed. -/
theorem saturated_operator_square
    (sat : Saturated D X) (closed : a.ClosedTests)
    (hq : Measurable q) (hp : Measurable p) (hi : Measurable i) (hj : Measurable j)
    (hc : Measurable c) (hd : Measurable d) (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) (ht : Measurable t) (hm : Measurable row) (hr : Measurable r)
    (hcd : Measurable[obs row] (fun w => (c (p w),d (p w))))
    (first : a.Reads X n (obs q) (obs (i ∘ p)) (obs row) (obs (r ∘ row)))
    (left : a.Reads X n (obs q) (obs (fun w => (x w,z w))) (obs p) (obs (c ∘ p)))
    (right : a.Reads X n (obs q) (obs (fun w => (y w,t w))) (obs p) (obs (d ∘ p)))
    (av : a.Reads X n (obs q) (obs y)
      (obs p ⊔ obs (fun w => (x w,z w))) (obs (i ∘ p) ⊔ obs x))
    (al : a.Reads X n (obs q) (obs t)
      (obs p ⊔ obs (fun w => (x w,z w))) (obs (j ∘ p) ⊔ obs z))
    (bu : a.Reads X n (obs q) (obs x)
      (obs p ⊔ obs (fun w => (y w,t w))) (obs (i ∘ p) ⊔ obs y))
    (bw : a.Reads X n (obs q) (obs z)
      (obs p ⊔ obs (fun w => (y w,t w))) (obs (j ∘ p) ⊔ obs t)) :
    ∀ᵐ b ∂(X.val.base.L (n+2)).μ.map q, let ρ := cells (X.val.base.L (n+2)).μ q b
      TenPairs ρ p i j c d x y z t row r → OperatorSquare ρ p i j c d x y z t := by
  letI : Nonempty I := Nonempty.map (i ∘ p) inferInstance
  have h₀ := first.disintegrate sat closed hq (hi.comp hp) hm hr
  have h₁ := left.disintegrate sat closed hq (hx.prodMk hz) hp hc
  have h₂ := right.disintegrate sat closed hq (hy.prodMk ht) hp hd
  have h₃ := Reads.corner (a := a) (X := X) (n := n) (e := Prod.fst) (i := i)
    (w := fun ω => (x ω,z ω)) av sat closed hq hy hp (hx.prodMk hz) hi measurable_fst
  have h₄ := Reads.corner (a := a) (X := X) (n := n) (e := Prod.snd) (i := j)
    (w := fun ω => (x ω,z ω)) al sat closed hq ht hp (hx.prodMk hz) hj measurable_snd
  have h₅ := Reads.corner (a := a) (X := X) (n := n) (e := Prod.fst) (i := i)
    (w := fun ω => (y ω,t ω)) bu sat closed hq hx hp (hy.prodMk ht) hi measurable_fst
  have h₆ := Reads.corner (a := a) (X := X) (n := n) (e := Prod.snd) (i := j)
    (w := fun ω => (y ω,t ω)) bw sat closed hq hz hp (hy.prodMk ht) hj measurable_snd
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅,h₆] with b h0 h1 h2 h3 h4 h5 h6
  intro ρ pairs
  exact pairs.operators hp hi hj hc hd hx hy hz ht hm hr hcd h0 h1 h2 h3 h4 h5 h6

end Operators
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
