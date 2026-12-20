import Dynamics.JKernel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
def separates (K : Type) [CommGroup K] [TopologicalSpace K] : Prop :=
  ∀ x y : K, x ≠ y → ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ χ y

def tones (K : Type) [CommGroup K] [TopologicalSpace K] : Set C(K, ℂ) :=
  {f | ∃ χ : K →* Circle, Continuous χ ∧ ∀ x, f x = (χ x : ℂ)}
def harm (K : Type) [CommGroup K] [TopologicalSpace K] := Submodule.span ℂ (tones K)

omit [IsTopologicalGroup K] in
theorem harmonic_mul {f g : C(K, ℂ)} (hf : f ∈ harm K) (hg : g ∈ harm K) :
    f * g ∈ harm K := by
  refine Submodule.span_induction (s := tones K) (p := fun f _ => f * g ∈ harm K)
    ?_ ?_ ?_ ?_ hf
  · intro x hx
    refine Submodule.span_induction (s := tones K) (p := fun g _ => x * g ∈ harm K)
      ?_ ?_ ?_ ?_ hg
    · intro y hy
      obtain ⟨a,ha,ea⟩ := hx
      obtain ⟨b,hb,eb⟩ := hy
      apply Submodule.subset_span
      refine ⟨a*b,ha.mul hb,fun z => ?_⟩
      rw [ContinuousMap.mul_apply,ea,eb]; rfl
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]; exact (harm K).add_mem hu hv
    · intro t u _ hu
      rw [mul_smul_comm]; exact (harm K).smul_mem _ hu
  · simp
  · intro u v _ _ hu hv
    rw [add_mul]; exact (harm K).add_mem hu hv
  · intro t u _ hu
    rw [smul_mul_assoc]; exact (harm K).smul_mem _ hu

omit [IsTopologicalGroup K] in
theorem harmonic_star {f : C(K, ℂ)} (hf : f ∈ harm K) : star f ∈ harm K := by
  refine Submodule.span_induction (s := tones K) (p := fun f _ => star f ∈ harm K)
    ?_ ?_ ?_ ?_ hf
  · rintro x ⟨a,ha,ea⟩
    apply Submodule.subset_span
    refine ⟨a⁻¹,ha.inv,fun z => ?_⟩
    rw [ContinuousMap.star_apply,ea]
    exact (Circle.coe_inv_eq_conj _).symm
  · simp
  · intro u v _ _ hu hv
    rw [star_add]; exact (harm K).add_mem hu hv
  · intro t u _ hu
    rw [star_smul]; exact (harm K).smul_mem _ hu

def poly (K : Type) [CommGroup K] [TopologicalSpace K] : StarSubalgebra ℂ C(K, ℂ) where
  carrier := (harm K : Set C(K, ℂ))
  mul_mem' := harmonic_mul
  add_mem' := (harm K).add_mem
  zero_mem' := (harm K).zero_mem
  algebraMap_mem' := by
    intro r
    have h : 1 ∈ harm K := Submodule.subset_span (s := tones K) ⟨1,continuous_const,fun _ => rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (harm K).smul_mem r h
  star_mem' := harmonic_star

omit [IsTopologicalGroup K] in
theorem poly_dense [CompactSpace K] (sep : separates K) (f : C(K, ℂ)) (ε : ℝ)
    (he : 0 < ε) : ∃ g ∈ harm K, ‖f - g‖ < ε := by
  have hs : (poly K).SeparatesPoints := by
    intro x y h
    obtain ⟨χ,hc,hxy⟩ := sep x y h
    let c : C(K, ℂ) := ⟨fun x => (χ x : ℂ),continuous_subtype_val.comp hc⟩
    exact ⟨c,⟨c,Submodule.subset_span (s := tones K) ⟨χ,hc,fun _ => rfl⟩,rfl⟩,
      fun hx => hxy (Subtype.ext hx)⟩
  have hm : f ∈ (poly K).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (poly K) hs]
    trivial
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp (show f ∈ closure (poly K : Set C(K,ℂ)) from hm) ε he
  exact ⟨g,hg,by rwa [← dist_eq_norm]⟩


