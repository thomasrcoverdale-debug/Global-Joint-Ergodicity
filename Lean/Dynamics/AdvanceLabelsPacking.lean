import Dynamics.AdvanceLabelsGrid

/-! # A packing proof of infinitude in every strip

Pulled-back names that occur at the active returns all lie in one list
and are uniformly separated. Classify their times by a finite coloring.
If the corrected strip orbit were finite, each color of the pulled-back
names would lie in finitely many small balls, a contradiction. This
argument requires no rotation factor or relation between the strip
coordinates and a factor. It is uniform in the choice of corrections.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

variable {H Q : Type} [MetricSpace H] [AddCommGroup Q] [AddAction Q H] [IsIsometricVAdd Q H]

private theorem packing {P C : Set H} (hC : C.Finite) {ε : ℝ}
    (sep : ∀ x ∈ P, ∀ y ∈ P, dist y x < ε → y = x)
    (cover : ∀ x ∈ P, ∃ c ∈ C, dist x c < ε/2) : P.Finite := by
  let B (c : H) := P ∩ Metric.ball c (ε/2)
  have h (c : H) : (B c).Subsingleton := by
    intro x hx y hy
    apply sep y hy.1 x hx.1
    have h1 := Metric.mem_ball.mp hx.2
    have h2 := Metric.mem_ball.mp hy.2
    linarith [dist_triangle x c y,dist_comm y c]
  apply (hC.biUnion (fun c _ => (h c).finite)).subset
  intro x hx
  obtain ⟨c,hc,hd⟩ := cover x hx
  exact Set.mem_iUnion₂.mpr ⟨c,hc,hx,hd⟩

/-- No equivariance or composition law is needed for the correction
operators here. They only have to be close to the identity at the
centre of this particular piece. -/
theorem strip_packing (S : ℤ →+ Q) (w : ℕ → H) (active : Set ℕ)
    (b c : H) (ε : ℝ) (he : 0 < ε) (hb : dist b c < ε / 20)
    (hw : ∀ n ∈ active, dist (w n) c < ε / 20)
    (inf : ((fun n : ℕ => -S n +ᵥ w n) '' active).Infinite)
    (sep : ∀ x ∈ (fun n : ℕ => -S n +ᵥ w n) '' active,
      ∀ y ∈ (fun n : ℕ => -S n +ᵥ w n) '' active, dist y x < ε → y = x)
    {I : Type} [Fintype I] (θ : I → ℝ) {r : ℝ} (hr : 0 < r)
    {q : ℤ} (hq : 0 < q) (R : ℤ → Q)
    (small : ∀ v : Lattice I, ‖stripMap θ v‖ < r →
      dist (R (q*v.1) +ᵥ c) c < ε / 20) :
    ((fun m : ℤ => (R (q*m) - S (q*m)) +ᵥ b) ''
      {m | ∃ a, ‖stripMap θ (m,a)‖ < r}).Infinite := by
  intro fin
  obtain ⟨A,_,color,valid⟩ := strip_colors θ hr hq
  have ex (a : A) : ∃ d : ℤ, ∀ n : ℤ, color n = a → color n = color d := by
    by_cases h : ∃ d : ℤ, color d = a
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,fun _ hn => hn.trans hd.symm⟩
    exact ⟨0,fun n hn => (h ⟨n,hn⟩).elim⟩
  choose d hd using ex
  have fc := Set.finite_iUnion (fun a : A => fin.image (fun x => -S (d a) +ᵥ x))
  apply inf
  apply packing fc sep
  rintro _ ⟨n,hn,rfl⟩
  obtain ⟨v,eq,hv⟩ := valid (n:ℤ) (d (color n)) (hd _ _ rfl)
  refine ⟨_,Set.mem_iUnion.mpr ⟨color n,_,⟨v.1,⟨v.2,hv⟩,rfl⟩,rfl⟩,?_⟩
  dsimp only
  have heq : -S (d (color n)) + (R (q*v.1) - S (q*v.1)) = -S n + R (q*v.1) := by
    have hn' := congrArg S eq
    rw [map_add] at hn'
    rw [hn']
    abel
  rw [← add_vadd,heq,add_vadd,dist_vadd]
  have hb' := dist_triangle (R (q*v.1) +ᵥ b) (R (q*v.1) +ᵥ c) c
  rw [dist_vadd] at hb'
  linarith [small v hv,hw n hn,dist_triangle (w n) c (R (q*v.1) +ᵥ b),
    dist_comm c (R (q*v.1) +ᵥ b)]

end Dynamics.Joint.Strip.Labels
