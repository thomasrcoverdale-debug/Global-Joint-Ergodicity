import Dynamics.SevenPinPositive
import Dynamics.SixthCriterion

/-! # Transport on the retained family implies a relation on moving positions

All positions may be included in the witness, even the zero-time one.
The anchor and its name are produced from its selected line. -/
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 190000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 22000
variable {ι J : Type} [Fintype ι] [Fintype J]

inductive Independent {U : Type} [MeasurableSpace U] (μ : Measure U) (D : Setting J U) : Prop where
  | mk {Ω V Γ Z : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Z]
      [StandardBorelSpace Ω] [StandardBorelSpace V] 
      {ρ : Measure Ω} [IsProbabilityMeasure ρ] {ν : Measure V} {β : Measure Z} [SFinite β]
      [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
      [MeasurableVAdd Γ U] [VAddInvariantMeasure Γ U μ] [SecondCountableTopology D.H]
      (B : Γ → D.Q)
      (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
      (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
      (ident : ∀ j n, D.T j n = ⇑((T j)^n))
      (generated : ∀ j n, ∃ g : Γ, D.T j n = (g +ᵥ ·))
      (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
      (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
        Summable (fun a => (h (D.name u a)) ^ 2))
      (x : Ω → U) (y : Ω → V) (mx : Measurable x) (my : Measurable y)
      (xy : ρ.map (fun ω => (y ω,x ω)) = ν.prod μ)
      (b : Ω → Z) (mb : Measurable b)
      (xb : ρ.map (fun ω => (x ω,b ω)) = μ.prod β)
      {L : V → Type} [∀ v, AddCommGroup (L v)] (w : ∀ v, L v → D.H) (p : Ω → D.Q)
      (mp : ∀ (c : D.H) (q : D.Q), Measurable (fun ω => dist (p ω +ᵥ c) (q +ᵥ c)))
      {E : Set Z} (mE : MeasurableSet E) (pE : 0 < β E)
      (carr : ∀ᵐ ω ∂ρ, b ω ∈ E → Carries (D.name (x ω)) (w (y ω)) (p ω))
      (a : ∀ u, ℕ → D.I u) (sur : ∀ u, Function.Surjective (a u))
      (near : ∀ j c, Measurable (fun u => dist (D.b j u) c))
      (meas : ∀ j n, Measurable (fun u => dist (D.name u (a u n)) (D.b j u)))

theorem relation_of_transport {q : ℕ → Times ι → ℝ} {moving : Set ι} {e : J ↪ ι}
    (law : ∀ n, Law (q n)) (mov : Moving q moving)
    {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U] [StandardBorelSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {η : Measure Y} [IsProbabilityMeasure η]
    {κ : Kernel U Y} [IsMarkovKernel κ]
      (D : Setting J U) (mark : e D.i ∈ moving)
      (u : Y → U) (hu : Measurable u) (decomp : η = κ ∘ₘ μ)
      (χ f : J → Y → ℂ) (hχ : ∀ j, BM (χ j)) (hf : ∀ j, BM (f j))
      (R : J → ℤ → Y ≃ᵐ Y) (d : FibreTransport D μ κ u χ f R)
      (pos : Positive (fun n => mean (q n) (fun t => ‖∫ y, ∏ j,
        lineProjection κ u (χ j) (f j) (R j (t (e j)) y) ∂η‖)))
      (sq : ∀ᵐ v ∂μ, ∀ᵐ z ∂(κ v).prod (κ v),
        Tendsto (fun n => square (fun m : ℕ => fun y => f D.i (R D.i m y)) n z) atTop (𝓝 0))
    (data : Independent μ D) : Relation q moving := by
  cases data with
  | @mk Ω V Γ Z _ _ _ _ _ ρ _ ν β _ _ _ _ _ _ _ inst B acts T pres ident generated commute coord x y mx my xy
      b mb xb L _ w p mp E mE pE carr a sur near meas =>
    by_cases all : ∀ j, e j ∈ moving
    · refine ⟨J,inferInstance,e,all,?_⟩
      refine fixed_of_independent_transport D (fun (t : Times ι) j => t (e j)) q law u hu decomp χ f hχ hf
        R d (fun _ => 1) ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
        (fun _ => 0) d.no_anchor ?_ sq B acts T pres ident generated commute coord
        x y mx my xy b mb xb w p mp mE pE carr a sur near meas
      simpa only [one_mul] using pos
    obtain ⟨l,hl⟩ := not_forall.mp all
    have diff : D.i ≠ l := fun h => hl (h ▸ mark)
    rcases mov with eq | ⟨k,eq,zero⟩
    · rw [eq] at hl
      exact (hl trivial).elim
    have ek : e l = k := by
      rw [eq] at hl
      exact not_not.mp hl
    let sub : Pin.Rest l ↪ ι := ⟨fun j => e j.val, fun _ _ h => Subtype.ext (e.injective h)⟩
    have good (j : Pin.Rest l) : sub j ∈ moving := by
      rw [eq]
      intro hj
      exact (mem_erase.mp j.property).1 (e.injective (hj.trans ek.symm))
    have hz : ∀ n t, q n t ≠ 0 → t (e l) = 0 := by simpa only [ek] using zero
    letI : SecondCountableTopology (Pin.drop D l diff).H := inst
    refine ⟨Pin.Rest l,inferInstance,sub,good,?_⟩
    exact fixed_of_independent_transport (Pin.drop D l diff) (fun (t : Times ι) j => t (sub j)) q law
      u hu decomp (fun j => χ j.val) (fun j => f j.val) (fun j => hχ j.val) (fun j => hf j.val)
      (fun j => R j.val) (Pin.restTransport D d l diff) (lineProjection κ u (χ l) (f l))
      (bounded_lineProjection hu (hχ l) (hf l)) (d.pick l) (Pin.anchor D d l diff)
      (Pin.positive D d (time := fun (t : Times ι) j => t (e j)) pos l hz) sq B acts
      (fun j => T j.val) (fun j => pres j.val) (fun j => ident j.val)
      (fun j => generated j.val) (fun j => commute j.val) coord
      x y mx my xy b mb xb w p mp mE pE carr a sur (fun j => near j.val) (fun j => meas j.val)

end Dynamics.JointRotation.Join.Single
