import Dynamics.FifthTransportProfile

/-! # Completing a square of matched exact lines

A column tuple through each cell in the initial row determines a compatible
labeling everywhere. Apply the exact-product dichotomy to the *row states*.
The given row rules out orthogonality, so every row is exact.
-/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

variable {I K : Type} [Fintype I] [MeasurableSpace K]
  {σ : Measure (I → I → K)} {ρ θ : I → Measure (I → K)}
  [IsProbabilityMeasure σ] [∀ i, IsProbabilityMeasure (ρ i)]

/-- All row products are constant if one is, assuming column exactness
and the proper row product laws. -/
theorem exact_rows (hk : 3 ≤ Fintype.card I)
    (row : ∀ i, MeasurePreserving (fun y => y i) σ (ρ i))
    (col : ∀ j, MeasurePreserving (fun y i => y i j) σ (θ j))
    (proper : ∀ t : Finset I, t ≠ univ →
      σ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => ρ i.val))
    {c : I → I → K → ℂ} (hc : ∀ j, ExactProduct (θ j) (c j))
    {a : I} (ha : ExactProduct (ρ a) (fun j => c j a)) :
    ∀ i, ExactProduct (ρ i) (fun j => c j i) := by
  let P (i : I) (x : I → K) := ∏ j, c j i (x j)
  have mP (i) : Measurable (P i) :=
    univ.measurable_prod fun j _ => ((hc j).1 i).comp (measurable_pi_apply _)
  have uP (i x) : ‖P i x‖ = 1 := by
    unfold P
    rw [norm_prod]
    simp [show ∀ j, ‖c j i (x j)‖ = 1 from fun j => (hc j).2.1 _ _]
  have ep : ExactProduct σ P := by
    choose z hz he using fun j => (hc j).2.2
    refine ⟨mP,uP,∏ j, z j,by simp [norm_prod,hz],?_⟩
    have eq (j) : ∀ᵐ y ∂σ, ∏ i, c j i (y i j) = z j :=
      (col j).quasiMeasurePreserving.ae (he j)
    filter_upwards [ae_all_iff.mpr eq] with y hy
    unfold P
    rw [Finset.prod_comm]
    exact prod_congr rfl (fun j _ => hy j)
  have one : ExactProduct σ (fun _ _ => 1) :=
    ⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩
  rcases one.partners ep hk row proper with h|h
  · obtain ⟨z,hz,e⟩ := ha.2.2
    have eq : LineEq (ρ a) (P a) (fun _ => 1) :=
      ⟨z,hz,e.mono fun _ hx => by rw [mul_one]; exact hx⟩
    exact (eq.symm.overlap (fun _ => norm_one) (h a)).elim
  · intro i
    obtain ⟨z,hz,e⟩ := h i
    exact ⟨fun j => (hc j).1 i,fun j x => (hc j).2.1 i x,z,hz,
      e.mono fun _ hx => by rw [mul_one] at hx; exact hx⟩

namespace Atlas
variable [Nonempty I]
  {η : I → I → Measure K} [∀ i j, IsProbabilityMeasure (η i j)]
  {χ ψ : I → I → Option (I → ℕ) → K → ℂ}
  (A : ∀ i, Atlas (ρ i) (η i) (χ i))
  (B : ∀ j, Atlas (θ j) (fun i => η i j) (ψ j))

/-- Indices have arbitrary phases and independent row and column enumerations.
Only the first row's occurrence in the columns is required. -/
theorem complete_square (hk : 3 ≤ Fintype.card I)
    (row : ∀ i, MeasurePreserving (fun y => y i) σ (ρ i))
    (col : ∀ j, MeasurePreserving (fun y i => y i j) σ (θ j))
    (proper : ∀ t : Finset I, t ≠ univ →
      σ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => ρ i.val))
    (a : I) (marg : ∀ j, MeasurePreserving (fun y => y j) (ρ a) (η a j))
    (l : (A a).Label) (occ : ∀ j, Appears (θ j) a (η a j) ((A a).rep l j)) :
    ∃! pair : ((i : I) → (A i).Label) × ((j : I) → (B j).Label), pair.1 a = l ∧
      ∀ i j, LineEq (η i j) ((A i).rep (pair.1 i) j) ((B j).rep (pair.2 j) i) := by
  have cols (j : I) : ∃ n : (B j).Label,
      LineEq (η a j) ((A a).rep l j) ((B j).rep n a) := by
    obtain ⟨b,hb,eb⟩ := occ j
    obtain ⟨n,hn⟩ := (B j).realise hb
    exact ⟨n,eb.trans (hn a)⟩
  choose n hn using cols
  let c (j : I) := (B j).rep (n j)
  have hc (j) : ExactProduct (θ j) (c j) := (B j).exact_rep (n j)
  have ha : ExactProduct (ρ a) (fun j => c j a) := by
    choose z hz he using fun j => (hn j).symm
    obtain ⟨w,hw,ew⟩ := ((A a).exact_rep l).2.2
    refine ⟨fun j => (hc j).1 a,fun j x => (hc j).2.1 _ _,(∏ j, z j) * w,
      by simp [norm_mul,norm_prod,hz,hw],?_⟩
    have eq (j) : ∀ᵐ y ∂ρ a, c j a (y j) = z j * (A a).rep l j (y j) :=
      (marg j).quasiMeasurePreserving.ae (he j)
    filter_upwards [ae_all_iff.mpr eq,ew] with y hy h
    simp_rw [hy,prod_mul_distrib,h]
  have ex := exact_rows hk row col proper hc ha
  choose r hr using fun i => (A i).realise (ex i)
  refine ⟨(r,n),⟨?_,fun i j => (hr i j).symm⟩,?_⟩
  · exact (A a).unique a ((hr a a).symm.trans (hn a).symm)
  · rintro ⟨r',n'⟩ ⟨e,h⟩
    change r' a = l at e
    have ec : n' = n := by
      funext j
      have ej : LineEq (η a j) ((A a).rep (r' a) j) ((B j).rep (n' j) a) := h a j
      rw [e] at ej
      exact (B j).unique a (ej.symm.trans (hn j))
    subst n'
    refine Prod.ext ?_ rfl
    funext i
    exact (A i).unique a ((h i a).trans (hr i a))

end Atlas

end Dynamics.JointRotation.Join
