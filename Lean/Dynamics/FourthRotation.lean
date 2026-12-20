import Dynamics.FourthProper
import Dynamics.FourthProduct
import Dynamics.FourthOffsets
import Dynamics.FourthSquare

/-! Disintegrate a supporting law on the retained coordinates.
The product statement concerns every proper marginal simultaneously.
The full tensor remains nonzero on a positive set of parameters. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Diagonal Plane.Stationary
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000

section Data
variable {I K ι : Type} [Fintype I] [MeasurableSpace K]
  {k : ProbabilityMeasure (I → K)} {m : Measure K} [IsProbabilityMeasure m]
  {V : ι → Equiv.Perm K} {d : K → ℕ → Bool} {f : I → K → ℂ}

/-- Data on the original coded states, before any enlargement of the state space. -/
structure RotationData (k : ProbabilityMeasure (I → K)) (m : Measure K)
    (d : K → ℕ → Bool) (f : I → K → ℂ) (κ : Kernel (ℕ → Bool) K)
    (ξ : Kernel (I → ℕ → Bool) (I → K)) : Prop where
  measurable : Measurable d
  links : ∀ i : I, ∃ q : (ℕ → Bool) → I → ℕ → Bool, Measurable q ∧
    ∀ᵐ y ∂k.toMeasure, rotationTuple d y = q (d (y i))
  localGraph : GraphLaw m d κ
  fullGraph : GraphLaw k.toMeasure (rotationTuple d) ξ
  localLaw : m = κ ∘ₘ m.map d
  fullLaw : k.toMeasure = ξ ∘ₘ k.toMeasure.map (rotationTuple d)
  read : ∀ᵐ z ∂m.map d, ∀ᵐ x ∂κ z, d x = z
  marginal : ∀ i : I, MeasurePreserving (fun q => q i) (k.toMeasure.map (rotationTuple d)) (m.map d)
  centred : ∀ i, m[f i|MeasurableSpace.comap d inferInstance] =ᵐ[m] 0
  regular : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
    (∀ᵐ y ∂ξ q, rotationTuple d y = q) ∧
    (∀ i, MeasurePreserving (fun y => y i) (ξ q) (κ (q i))) ∧
    (∀ i, (∫ x, f i x ∂κ (q i)) = 0) ∧
    ∀ t : Finset I, t ≠ univ →
      (ξ q).map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => κ (q i.val))
  signal : ∃ᶠ q in ae (k.toMeasure.map (rotationTuple d)),
    (∫ y, ∏ i, f i (y i) ∂ξ q) ≠ 0

theorem ProperProjections.rotation [StandardBorelSpace K] [Nonempty K]
    (H : ProperProjections k m V) (hs : Sides m k)
    (hd : FactorCode m (eigenField m V) d)
    (link : ∀ i : I, ∃ q : (ℕ → Bool) → I → ℕ → Bool, Measurable q ∧
      ∀ᵐ y ∂k.toMeasure, rotationTuple d y = q (d (y i)))
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i y, ‖f i y‖ ≤ 1)
    (hc : ∀ i, m[f i|eigenField m V] =ᵐ[m] 0) (hn : tensorValue f k ≠ 0) :
    RotationData k m d f (cells m d) (cells k.toMeasure (rotationTuple d)) := by
  have md := hd.measurable.mono hd.le le_rfl
  have mp := rotationTuple.meas (I := I) md
  have hy (i : I) : MeasurePreserving (fun y => y i) k.toMeasure m :=
    ⟨measurable_pi_apply _,hs i⟩
  have he (i : I) : MeasurePreserving (fun q => q i) (k.toMeasure.map (rotationTuple d)) (m.map d) :=
    cells.side mp (hy i) (measurable_pi_apply i) md (ae_of_all _ fun _ => rfl)
  have bm i : BM (f i) := ⟨hf i,1,zero_le_one,bf i⟩
  have hc' i : m[f i|MeasurableSpace.comap d inferInstance] =ᵐ[m] 0 :=
    (hd.condExp (bm i).int).trans (hc i)
  refine ⟨md,link,cells.graph md,cells.graph mp,cells.mixture md,cells.mixture mp,
    cells.read md,he,hc',?_,?_⟩
  · have side (i : I) := cells.of_link mp (hy i) (measurable_pi_apply i) md
      (ae_of_all _ fun _ => rfl) (link i)
    have cent (i : I) : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
        (∫ x, f i x ∂cells m d (q i)) = 0 := by
      have e : ∀ᵐ z ∂m.map d, (∫ x, f i x ∂cells m d z) = 0 := by
        apply (ae_map_iff md.aemeasurable (measurableSet_eq_fun
          ((hf i).stronglyMeasurable.integral_kernel (κ := cells m d)).measurable measurable_const)).mpr
        exact (cells.expect md (bm i)).trans (hc' i)
      exact (he i).quasiMeasurePreserving.ae e
    let η (i : I) := (cells m d).comap (fun q : I → ℕ → Bool => q i) (measurable_pi_apply _)
    have prod := simultaneous_products (η := η) (ξ := cells k.toMeasure (rotationTuple d))
      (π := k.toMeasure.map (rotationTuple d)) (H.conditional hs hd link)
    filter_upwards [cells.read (η := k.toMeasure) mp,ae_all_iff.mpr side,ae_all_iff.mpr cent,prod]
      with q hq h₁ h₂ h₃
    exact ⟨hq,h₁,h₂,h₃⟩
  · have b : BM (fun y : I → K => ∏ i, f i (y i)) := by
      refine ⟨univ.measurable_prod (fun i _ => (hf i).comp (measurable_pi_apply _)),
        1,zero_le_one,fun y => ?_⟩
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => bf i _
    intro h
    apply hn
    unfold tensorValue
    rw [fibre_integral (cells.mixture mp) b.int]
    apply integral_eq_zero_of_ae
    exact h.mono fun _ hh => not_ne_iff.mp hh

end Data

end Dynamics.JointRotation.Join
