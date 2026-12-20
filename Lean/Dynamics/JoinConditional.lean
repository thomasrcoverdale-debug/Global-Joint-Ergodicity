import Dynamics.JoinDensity

/-! Equation (10) in terms of mathlib conditional expectation, for
complex-valued L² observables. The limit assumption refers only to
the level maps, their pointwise compatibility and sigma generation. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation

universe u v
namespace Family

/-- Existence of compatible countable extension limits. No density,
orthogonality or maximal energy is built into this requirement. -/
def Limits (D : Family.{u,v}) : Prop :=
  ∀ (A : ℕ → D.Obj) (e : ∀ n, D.Arrow (A n) (A (n+1))),
    ∃ (b : D.Obj) (leg : ∀ n, D.Arrow (A n) b),
      (∀ n k x, (D.link (e n) k).map ((D.link (leg (n+1)) k).map x) =
        (D.link (leg n) k).map x) ∧
      (∀ k, (D.level b k).m = MeasurableSpace.generateFrom
        (cylinders (fun n => D.link (leg n) k)))

variable {D : Family.{u,v}}

theorem Limits.closed (h : D.Limits) : D.Closed := by
  intro A e
  obtain ⟨b,leg,comm,hgen⟩ := h A e
  refine ⟨⟨b,leg,fun n k => Link.compose (D.link (e n) k)
    (D.link (leg (n+1)) k) (comm n k),?_⟩⟩
  intro k
  exact dense_cylinders (fun n => D.link (e n) k) (fun n => D.link (leg n) k)
    (fun n => comm n k) (hgen k)

private theorem conditional_eq {a : Level} {g : a.X → ℂ} (h : MemLp g 2 a.μ) :
    (proj a (h.toLp g) : a.X → ℂ) =ᵐ[a.μ] a.μ[g | a.H] :=
  MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) a.sub h

theorem Saturated.conditional {b : D.Obj} (h : D.Saturated b) {c : D.Obj}
    (f : D.Arrow b c) (k : ℕ) {g : (D.level b k).X → ℂ}
    (hg : MemLp g 2 (D.level b k).μ) :
    let B := D.level b k
    let C := D.level c k
    let π := (D.link f k).map
    C.μ[g ∘ π | C.H] =ᵐ[C.μ] (B.μ[g | B.H]) ∘ π := by
  intro B C π
  let e := D.link f k
  have eq : (proj C (e.pull (hg.toLp g)) : C.X → ℂ) =ᵐ[C.μ] C.μ[g ∘ π | C.H] :=
    conditional_eq (a := C) (hg.comp_measurePreserving e.preserve)
  refine eq.symm.trans ?_
  have hproj : proj C (e.pull (hg.toLp g)) = e.pull (proj B (hg.toLp g)) :=
    h f k _
  rw [hproj]
  exact (e.coe _).trans (e.preserve.quasiMeasurePreserving.ae_eq (conditional_eq (a := B) hg))

/-- Simultaneous saturation. The candidate family is allowed to have
different level spaces and multiple distinct maps between two objects.
The final equality quantifies over *all* subsequent extensions. -/
theorem simultaneous_conditional (h : D.Limits) (a : D.Obj) :
    ∃ b : D.Obj, Nonempty (D.Arrow a b) ∧
      ∀ {c : D.Obj} (f : D.Arrow b c) (k : ℕ) (g : (D.level b k).X → ℂ),
        MemLp g 2 (D.level b k).μ →
        let B := D.level b k
        let C := D.level c k
        let π := (D.link f k).map
        C.μ[g ∘ π | C.H] =ᵐ[C.μ] (B.μ[g | B.H]) ∘ π := by
  obtain ⟨b,e,hb⟩ := simultaneous D h.closed a
  exact ⟨b,e,fun f k _ hg => hb.conditional f k hg⟩

end Family
end Dynamics.JointRotation.Join.Saturation
