import Dynamics.SixthDictionary
import Dynamics.SixthTransportProfiles
/-! # Conditional occurrence of fixed local labels -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.LocalChart
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
variable {T Q K I : Type} [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace Q] [MeasurableSpace K] [Fintype I]
    {ν : Measure T} {π : Measure Q} {k : I → Kernel T Q} [∀ i, IsMarkovKernel (k i)]
    {κ : Kernel T K} [IsMarkovKernel κ] {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ]
    {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {e : I → Q → T} {u : K → T}
open Profiles
abbrev Key (I : Type) := Option (I × Index I)

def sections (u : K → T) (L : Index I → K → ℂ) (D : Index I → Set T) :
    I → Key I → K → ℂ :=
  cut u (withOne I L) (fun p : I × Index I => D p.2) Prod.snd Prod.fst

def presence (Z : Q → Measure Q) (W : I → Index I → Set Q) : Key I → Set Q
  | none => Set.univ
  | some j => {b | 0 < Z b (W j.1 j.2)}

variable {L : Index I → K → ℂ} {D : Index I → Set T} {E : Index I → Set Q}
    (h : DrawSystem π ν k κ ξ η e u) (r : Dictionary π ν k κ ξ e L D E)

omit [StandardBorelSpace T] [IsMarkovKernel ξ] [∀ i, IsMarkovKernel (η i)]
    [∀ i, IsMarkovKernel (k i)] [IsMarkovKernel κ] in
include h r in
theorem Dictionary.sections_valid :
    (∀ i j, BM (sections u L D i j)) ∧
    (∀ i j l, j ≠ l → ∀ᵐ t ∂ν,
      (∫ y, ⟪sections u L D i j y,sections u L D i l y⟫_ℂ ∂κ t) = 0) ∧
    (∀ i j, ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, sections u L D i j y = 0) ∨
      (∫ y, ⟪sections u L D i j y,sections u L D i j y⟫_ℂ ∂κ t) = 1) := by
  let A := fun j : I × Index I => D j.2
  have laws := cut_properties (A := A) (idx := Prod.snd) (slot := Prod.fst)
    r.ortho h.read (fun _ => Set.Subset.rfl) (ae_of_all _ fun t n hn i =>
      ⟨(i,n),⟨rfl,rfl,hn⟩,fun j eq => Prod.ext eq.2.1 eq.1⟩)
  exact ⟨cut_bm h.lower r.ortho.bm (fun p => r.domain p.2),
    fun i j l jl => laws.mono fun _ ht => ht.1 i j l jl,
    fun i j => laws.mono fun _ ht => ht.2 i j⟩

omit [StandardBorelSpace T] [IsMarkovKernel ξ] [∀ i, IsMarkovKernel (η i)]
    [∀ i, IsMarkovKernel (k i)] [IsMarkovKernel κ] in
theorem Dictionary.names (Z : Q → Measure Q) {W : I → Index I → Set Q}
    (inside : ∀ᵐ b ∂π, ∀ᵐ q ∂Z b, ∀ a, ExactProduct (ξ q) a → ∀ i,
      LineEq (κ (e i q)) (a i) (fun _ => 1) ∨
      ∃ n, e i q ∈ D n ∧ LineEq (κ (e i q)) (a i) (L n))
    (rr : ∀ᵐ b ∂π, ∀ᵐ q ∂Z b, ∀ i, ∀ᵐ y ∂κ (e i q), u y = e i q)
    (hit : ∀ᵐ b ∂π, ∀ᵐ q ∂Z b, ∀ i n, e i q ∈ D n →
      Appears (ξ q) i (κ (e i q)) (L n) → q ∈ W i n) :
    ∀ᵐ b ∂π, NamedAt κ ξ e Z (presence Z W) (sections u L D) b := by
  filter_upwards [inside,rr,hit] with b cb rb hb
  intro i
  have seen : ∀ᵐ q ∂Z b, ∀ n, q ∈ W i n → 0 < Z b (W i n) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : Z b (W i n) = 0
    · have no : ∀ᵐ q ∂Z b, q ∉ W i n := by
        simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hn
      exact no.mono fun _ nh hp => (nh hp).elim
    exact ae_of_all _ fun _ _ => pos_iff_ne_zero.mpr hn
  filter_upwards [cb,rb,hb,seen] with q cq rq hq sq
  intro v hv
  obtain ⟨a,ha,ea⟩ := slotExact_product hv
  rcases cq a ha i with ⟨z,_,hz⟩|⟨n,hn,eq⟩
  · exact ⟨none,Set.mem_univ _,z,ea.trans hz⟩
  have present := sq n (hq i n hn ⟨a,ha,eq.symm⟩)
  obtain ⟨z,_,hz⟩ := eq
  refine ⟨some (i,n),present,z,?_⟩
  filter_upwards [ea,hz,rq i] with y ev ey uy
  simp [ev,ey,sections,cut,Set.indicator,uy,hn,withOne]

end Dynamics.JointRotation.Join.LocalChart
