import Dynamics.AdvanceExactRelative
import Dynamics.AdvanceExactMeasurable

/-!
# Measurable unitary reduction for a square with constant Gram operators

Apply on the common active spaces, after restricting the four edges.
Every unitary depends on its own edge only. The reference paths are
fixed by a single sample of the original square.
-/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {U V W L : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]

variable {Ω X Y D P : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace D] [MeasurableSpace P]
  [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace Y]
  [StandardBorelSpace D] [StandardBorelSpace P]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x : Ω → X} {y : Ω → Y} {p : Ω → P} {d : Ω → D}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : P → W →L[ℂ] U} {N : D → L →L[ℂ] V}

set_option maxHeartbeats 800000 in
/-- A measurable square of unitaries satisfying the product identity
(A.2), all on U. The fixed reference is an actual sample, with no
diagonal evaluation of any almost-sure identity. -/
theorem measurable_unitary_square
    (hx : Measurable x) (hy : Measurable y) (hp : Measurable p) (hd : Measurable d)
    (mf : ∀ v, Measurable fun a => F a v) (mg : ∀ l, Measurable fun a => G a l)
    (mk : ∀ w, Measurable fun a => K a w) (mn : ∀ l, Measurable fun a => N a l)
    {R : V →L[ℂ] V} {S : L →L[ℂ] L} {T : W →L[ℂ] W} {Z : L →L[ℂ] L}
    (law : ∀ᵐ ω ∂ρ, Rect (F (x ω)) (G (y ω)) (K (p ω)) (N (d ω)) ∧
      DenseRange (F (x ω)) ∧ DenseRange (G (y ω)) ∧
      DenseRange (K (p ω)) ∧ DenseRange (N (d ω)) ∧
      Function.Injective (F (x ω)) ∧ Function.Injective (K (p ω)) ∧
      Function.Injective (N (d ω)) ∧
      (F (x ω))† ∘L F (x ω) = R ∧ (G (y ω))† ∘L G (y ω) = S ∧
      (K (p ω))† ∘L K (p ω) = T ∧ (N (d ω))† ∘L N (d ω) = Z) :
    ∃ (ω₀ : Ω) (A : X → U ≃ₗᵢ[ℂ] U) (B : Y → U ≃ₗᵢ[ℂ] U)
      (C : P → U ≃ₗᵢ[ℂ] U) (E : D → U ≃ₗᵢ[ℂ] U),
      (∀ u, Measurable fun a => A a u) ∧ (∀ u, Measurable fun a => B a u) ∧
      (∀ u, Measurable fun a => C a u) ∧ (∀ u, Measurable fun a => E a u) ∧
      ∀ᵐ ω ∂ρ, (∀ v, A (x ω) (F (x ω₀) v) = F (x ω) v) ∧
        (∀ l, B (y ω) (K (p ω₀) (G (y ω₀) l)) = K (p ω₀) (G (y ω) l)) ∧
        (∀ w, C (p ω) (K (p ω₀) w) = K (p ω) w) ∧
        (∀ l, E (d ω) (F (x ω₀) (N (d ω₀) l)) = F (x ω₀) (N (d ω) l)) ∧
        (∀ u, A (x ω) (E (d ω) u) = C (p ω) (B (y ω) u)) := by
  obtain ⟨ω₀,h₀,f₀,g₀,k₀,n₀,if₀,ik₀,in₀,fr₀,gr₀,kr₀,nr₀⟩ := law.exists
  let F₀ := F (x ω₀)
  let K₀ := K (p ω₀)
  let G₀ := G (y ω₀)
  let N₀ := N (d ω₀)
  have good : ∀ᵐ ω ∂ρ, ∃ A B C E : U ≃ₗᵢ[ℂ] U, (∀ v, A (F₀ v) = F (x ω) v) ∧
      (∀ l, B (K₀ (G₀ l)) = K₀ (G (y ω) l)) ∧ (∀ w, C (K₀ w) = K (p ω) w) ∧
      (∀ l, E (F₀ (N₀ l)) = F₀ (N (d ω) l)) ∧ (∀ u, A (E u) = C (B u)) := by
    filter_upwards [law] with ω hω
    obtain ⟨h,f,g,k,n,_,_,_,fr,gr,kr,nr⟩ := hω
    exact h₀.relative_square h f₀ k₀ n₀ if₀ ik₀ in₀ f g k n
      (fr.trans fr₀.symm) (gr.trans gr₀.symm) (kr.trans kr₀.symm) (nr.trans nr₀.symm)
  have dB : DenseRange (fun l => K₀ (G₀ l)) := k₀.comp g₀ K₀.continuous
  have dE : DenseRange (fun l => F₀ (N₀ l)) := f₀.comp n₀ F₀.continuous
  obtain ⟨A,mA,a⟩ := measurable_edge (F := fun i v => F i v) hx f₀ mf
    (good.mono (by rintro ω ⟨a,_,_,_,h,_⟩; exact ⟨a,h⟩))
  obtain ⟨B,mB,b⟩ := measurable_edge (F := fun j l => K₀ (G j l)) hy dB
    (fun l => K₀.continuous.measurable.comp (mg l))
    (good.mono (by rintro ω ⟨_,b,_,_,_,h,_⟩; exact ⟨b,h⟩))
  obtain ⟨C,mC,c⟩ := measurable_edge (F := fun i w => K i w) hp k₀ mk
    (good.mono (by rintro ω ⟨_,_,c,_,_,_,h,_⟩; exact ⟨c,h⟩))
  obtain ⟨E,mE,e⟩ := measurable_edge (F := fun j l => F₀ (N j l)) hd dE
    (fun l => F₀.continuous.measurable.comp (mn l))
    (good.mono (by rintro ω ⟨_,_,_,e,_,_,_,h,_⟩; exact ⟨e,h⟩))
  refine ⟨ω₀,A,B,C,E,mA,mB,mC,mE,?_⟩
  filter_upwards [law,a,b,c,e] with ω hω ha hb hc he
  refine ⟨ha,hb,hc,he,fun u => ?_⟩
  refine dE.induction_on u (isClosed_eq ((A _).continuous.comp (E _).continuous)
    ((C _).continuous.comp (B _).continuous)) ?_
  intro l
  have eq : F₀ (N₀ l) = K₀ (G₀ l) := DFunLike.congr_fun h₀.cross l
  rw [he,ha,eq,hb,hc]
  exact DFunLike.congr_fun hω.1.cross l

end Dynamics.JointRotation.Plane
