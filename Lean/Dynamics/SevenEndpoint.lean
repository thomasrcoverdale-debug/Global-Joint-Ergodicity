import Dynamics.PlusFinal
import Dynamics.SevenPinActual
import Dynamics.SevenTerm

/-! # From concrete transport of common sections to all graph laws

The open construction requires an action on the labels and a coupling.
The actual selected term, positive event, signed averages, and deletion
of the optional pinned index are handled by the checked implications. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {moving : Set ι}

def CommonTransport (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι),
    (∀ n, Law (r n)) → Moving r M → (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    Pairs ν V r → Projected ν V r M →
    ∀ o : Failure ν V r M,
      letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      ∀ (A : Data ν V r (encode V o.hb) o.u o.s) (B : Obj A.layout)
        [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X],
        A.ref = Sum.inl o.i → A.chosen = o.i → A.gen = modelTime V o.R o.i →
        Nonempty (Map A.raw B.val) → Rich A.layout B →
        ∀ d, FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d →
          ∀ᵐ z ∂(B.val.base.L 1).μ, Failure.Prepared A B d z →
          ∀ f : Failure.Family A B d z, ∀ᵐ w ∂Failure.baseFibre A B z,
          ∀ l : f.Term, l.w = w →
            Failure.TransportAt A B d z l.a (fun i => f.sectionFn (l.v i))

theorem CommonTransport.profile (construct : CommonTransport ι) : ProfileTransport ι := by
  intro Y _ ν _ V r M law mov erg inv co pairs pure o
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro A B _ _ _ ref chosen gen extn sat _ _
  have step := construct ν V r M law mov erg inv co pairs pure o A B ref chosen gen extn sat
  obtain ⟨d,z,hd,hz,p⟩ := Failure.prepare_typical A B extn gen erg inv pure sat
    (fun d z => Failure.Prepared A B d z →
      ∀ f : Failure.Family A B d z, ∀ᵐ w ∂Failure.baseFibre A B z,
      ∀ l : f.Term, l.w = w →
        Failure.TransportAt A B d z l.a (fun i => f.sectionFn (l.v i))) step
  obtain ⟨f⟩ := Failure.family_of_prepared A B p
  obtain ⟨l,hl⟩ := f.term hd p _ (hz p f)
  exact Failure.relation_at A B mov chosen hd p.2.2.1 l.eq l.test l.lines l.sq l.pos (hl l rfl)

end Dynamics.JointRotation.Join.Single
namespace Dynamics.JointRotation
open Join Diagonal Convergence Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem D_of_common_transport (h : Single.CommonTransport ι) : TheoremD ι :=
  D_of_profiles h.profile

theorem A_of_common_transport (h : Single.CommonTransport (Slots ι)) (hl : ∀ n, Law (ρ n)) :
    GlobalNorm ρ ↔ Cancels ρ := A_of_D (D_of_common_transport h) hl

theorem B_of_common_transport (h : Single.CommonTransport (Slots ι)) (hl : ∀ n, Law (ρ n))
    (ac : SubsequenceAC ρ) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : EssentialWeightedConclusion μ U ρ :=
  B_of_D (D_of_common_transport h) hl ac he hi co
end Dynamics.JointRotation
