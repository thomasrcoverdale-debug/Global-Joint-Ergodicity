import Mixed

/-! Standalone consumer tests. The first restates the numerical input, the
entropy convention and both conclusions, without using project definitions in
the type. The second directly checks the stronger recurrence in the paper.
These tests are outside the proof modules. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped ENNReal Classical
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T S : X → X}

example
    (input : ∀ c : ℝ, 0 < c → c < 1 / 2 →
      ∀ m : ℕ, ∀ a : Fin m → ℕ, Function.Injective a →
      ∀ t : Fin m → ℝ, (∃ i, ∀ k : ℤ, t i ≠ (k : ℝ)) →
      Tendsto (fun N : ℕ => (∑ n ∈ range N, Complex.exp
        ((↑(∑ i, (⌊((n + 1 + a i : ℕ) : ℝ) ^
          ((Real.log (n + 1 + a i : ℕ)) ^ c)⌋₊ : ℝ) * t i) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I))) / (N : ℂ)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ)
    (hz : ∀ (α : Type) [Fintype α] (F : X → α), (∀ a, MeasurableSet {x | F x = a}) →
      Tendsto (fun m : ℕ => (∑ b : Fin m → α,
        let p := μ.real {x | (fun i : Fin m => F (T^[i.val] x)) = b}
        (-p) * Real.log p) / (m:ℝ)) atTop (𝓝 0)) :
    let d := fun n : ℕ => ⌊(n : ℝ) ^ ((Real.log n) ^ c)⌋₊
    (∀ f g : Lp ℂ ∞ μ,
      let a := fun (N : ℕ) (x : X) =>
        (∑ n ∈ range N, f (T^[n+1] x) * g (S^[d (n+1)] x)) / (N:ℂ)
      let b := fun x => μ[⇑f|invariants T] x * μ[⇑g|invariants S] x
      (∀ N, MemLp (a N) 2 μ) ∧ MemLp b 2 μ ∧
        Tendsto (fun N => eLpNorm (fun x => a N x - b x) 2 μ) atTop (𝓝 0)) ∧
    (∀ A : Set X, MeasurableSet A →
      ∃ L : ℝ, μ.real A ^ 3 ≤ L ∧
        Tendsto (fun N : ℕ => (∑ n ∈ range N, μ.real (A ∩ (T^[n+1] ⁻¹' A) ∩
          (T^[d (n+1)] ⁻¹' A))) / (N:ℝ)) atTop (𝓝 L)) :=
  Mixed.conjecture_1_7 input hc hc' ht hs hz

example (d : ℕ → ℕ) (hd : Mixed.ShiftCancellation d)
    (ht : MeasurePreserving T μ μ) (hs : MeasurePreserving S μ μ) (hz : Mixed.KSZero μ T)
    (A : Set X) (ha : MeasurableSet A) :
    ∃ L : ℝ, μ.real A ^ 3 ≤ L ∧
      Tendsto (fun N : ℕ => (∑ n ∈ range N, μ.real (A ∩ (T^[n+1] ⁻¹' A) ∩
        (S^[d (n+1)] ⁻¹' A))) / (N:ℝ)) atTop (𝓝 L) :=
  (Mixed.mixed_averages ht hs hz hd).2 A ha

#print Mixed.FMK41
#print Mixed.FMK14
#print Mixed.ShiftCancellation
#print Dynamics.JointRotation.Sequences.AllPhases
#print Mixed.KSZero
#print Mixed.partitionEntropy
#print Mixed.superTime
#print Mixed.L2Limit
#print Mixed.Cubic
#check Mixed.mixed_averages
#check Mixed.fmk_two_maps
#check Mixed.conjecture_1_7
#check Mixed.conjecture_1_7_of_real
#check Mixed.condExp_aeInvariants
#eval IO.println "PASS. Reader checks"
