import Dynamics.FourthEnumerate
import Dynamics.FourthPrune
import Dynamics.FourthLocal
import Dynamics.FourthDetect

/-! A single list of bounded measurable functions on the local state
space. After any one supporting law is fixed, the same indices name
the partners across the entire tuple. The empty index is constant one. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
variable {I K : Type} [Fintype I] [MeasurableSpace K]
  {m : Measure K} {k : ProbabilityMeasure (I → K)}
  {d : K → ℕ → Bool} {f : I → K → ℂ}
  {κ : Kernel (ℕ → Bool) K} {ξ : Kernel (I → ℕ → Bool) (I → K)}

structure ExactList (k : ProbabilityMeasure (I → K)) (m : Measure K) (d : K → ℕ → Bool)
    (κ : Kernel (ℕ → Bool) K) (ξ : Kernel (I → ℕ → Bool) (I → K))
    (χ : I → Option (I → ℕ) → K → ℂ) : Prop where
  bounded : ∀ i j, BM (χ i j)
  identity : ∀ i, χ i none = fun _ => 1
  orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂m.map d, (∫ x, ⟪χ i j x,χ i l x⟫_ℂ ∂κ t) = 0
  normal : ∀ i j, ∀ᵐ t ∂m.map d, (∀ᵐ x ∂κ t, χ i j x = 0) ∨
    (∫ x, ⟪χ i j x,χ i j x⟫_ℂ ∂κ t) = 1
  tuples : ∀ᵐ q ∂k.toMeasure.map (rotationTuple d),
    (∀ n, (∀ i, χ i n =ᵐ[κ (q i)] 0) ∨
      ∃ b, ExactProduct (ξ q) b ∧ ∀ i, χ i n =ᵐ[κ (q i)] b i) ∧
    ∀ a, ExactProduct (ξ q) a → ∃ n, ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ᵐ x ∂κ (q i), a i x = c * χ i n x

theorem RotationData.dictionary [StandardBorelSpace K] [IsMarkovKernel κ] [IsMarkovKernel ξ]
    (R : RotationData k m d f κ ξ) (hk : 3 ≤ Fintype.card I) :
    ∃ χ, ExactList k m d κ ξ χ := by
  let π := k.toMeasure.map (rotationTuple d)
  let η (i : I) := κ.comap (fun q : I → ℕ → Bool => q i) (measurable_pi_apply i)
  have reg : ∀ᵐ q ∂π, AllProper ξ η q :=
    R.regular.mono (fun _ h => ⟨h.2.1,h.2.2.2⟩)
  obtain ⟨G,mg,hg,cover⟩ := enumerate_exact hk reg
  obtain ⟨H,mh,bh,one,hh⟩ := prune_with_one (ξ := ξ) (η := η) (π := π) (G := G)
    hk reg mg (ae_of_all _ hg)
  have h := R.local_lines H mh bh (hh.mono fun q hq =>
    ⟨fun n i => (hq.1 n).imp (fun e x => by rw [e]; rfl) (fun e => e.2.1 i), hq.2.1⟩)
  obtain ⟨χ,bm,orth,norm,agree,ident⟩ := h
  refine ⟨χ,bm,ident none one,orth,norm,?_⟩
  filter_upwards [hh,cover,agree] with q hq cq eq
  constructor
  · intro n
    rcases hq.1 n with h0|h1
    · left
      intro i
      have e := eq n i
      rw [h0] at e
      exact e
    · exact Or.inr ⟨_,h1,eq n⟩
  · intro a ha
    obtain ⟨n,ea⟩ := cq a ha
    obtain ⟨l,eb⟩ := hq.2.2 n
    refine ⟨l,fun i => ?_⟩
    obtain ⟨c,hc,ec⟩ := ea i
    obtain ⟨r,hr,er⟩ := eb i
    refine ⟨c*r,by rw [norm_mul,hc,hr,one_mul],?_⟩
    change ∀ᵐ x ∂κ (q i), a i x = c * G n q i x at ec
    change ∀ᵐ x ∂κ (q i), G n q i x = r * H l q i x at er
    filter_upwards [ec,er,eq l i] with x ex ey ez
    rw [ex,ey,ez,mul_assoc]

variable {χ : I → Option (I → ℕ) → K → ℂ}

theorem ExactList.names (L : ExactList k m d κ ξ χ) :
    ∀ᵐ q ∂k.toMeasure.map (rotationTuple d), ∀ i, ∀ v ∈ slotExact (ξ q) (κ (q i)) i,
      ∃ j, ∃ c : ℂ, ‖c‖ = 1 ∧ ⇑v =ᵐ[κ (q i)] fun x => c * χ i j x := by
  filter_upwards [L.tuples] with q hq
  intro i v hv
  obtain ⟨a,ha,ea⟩ := slotExact_product hv
  obtain ⟨j,hj⟩ := hq.2 a ha
  obtain ⟨c,hc,ec⟩ := hj i
  exact ⟨j,c,hc,ea.trans ec⟩

theorem ExactList.centered (L : ExactList k m d κ ξ χ) (i : I) (n : I → ℕ) :
    ∀ᵐ t ∂m.map d, (∫ x, χ i (some n) x ∂κ t) = 0 := by
  filter_upwards [L.orth i none (some n) (by simp)] with t h
  simpa only [L.identity,RCLike.inner_apply,starRingEnd_apply,star_one,mul_one] using h

end Dynamics.JointRotation.Join
