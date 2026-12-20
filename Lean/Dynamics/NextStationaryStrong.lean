import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith

/-! The strong topology on the unitary group of a separable Hilbert space.
Only evaluations at a dense sequence are needed to generate its Borel sets.
The instances are scoped to avoid changing any existing topology elsewhere. -/
open Topology TopologicalSpace Filter
noncomputable section
namespace Dynamics.JointRotation.Plane.Strong
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SecondCountableTopology H]

abbrev U (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H ≃ₗᵢ[ℂ] H

def sample (u : U H) (n : ℕ) := u (denseSeq H n)

scoped instance : TopologicalSpace (U H) :=
  TopologicalSpace.induced sample inferInstance

theorem embedding : IsEmbedding (sample (H := H)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro u v he
  exact DFunLike.coe_injective ((denseRange_denseSeq H).equalizer u.continuous v.continuous he)

scoped instance : T2Space (U H) := embedding.t2Space
scoped instance : MetrizableSpace (U H) := by
  letI : MetrizableSpace (ℕ → H) := UniformSpace.metrizableSpace
  exact embedding.metrizableSpace
scoped instance : SecondCountableTopology (U H) := embedding.isInducing.secondCountableTopology

theorem eval (x : H) : Continuous fun u : U H => u x := by
  refine continuous_iff_continuousAt.mpr fun u => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq H) x (ε/3) (by linarith)
  have he : Continuous fun v : U H => v (denseSeq H n) :=
    (continuous_apply n).comp embedding.continuous
  filter_upwards [Metric.tendsto_nhds.mp (he.tendsto u) (ε/3) (by linarith)] with v hv
  refine (dist_triangle4 (v x) (v (denseSeq H n)) (u (denseSeq H n)) (u x)).trans_lt ?_
  rw [v.isometry.dist_eq, u.isometry.dist_eq, dist_comm (denseSeq H n)]
  linarith

theorem apply_continuous : Continuous fun p : U H × H => p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hv : Continuous fun q : U H × H => q.1 p.2 := (eval _).comp continuous_fst
  filter_upwards [Metric.tendsto_nhds.mp (hv.tendsto p) (ε/2) (by linarith),
    Metric.tendsto_nhds.mp (continuous_snd.tendsto p) (ε/2) (by linarith)] with q hq hq'
  refine (dist_triangle (q.1 q.2) (q.1 p.2) (p.1 p.2)).trans_lt ?_
  rw [q.1.isometry.dist_eq]
  linarith

scoped instance : IsTopologicalGroup (U H) where
  continuous_mul := by
    refine continuous_induced_rng.mpr (continuous_pi fun n => ?_)
    exact apply_continuous.comp
      (continuous_fst.prodMk ((eval (denseSeq H n)).comp continuous_snd))
  continuous_inv := by
    refine continuous_induced_rng.mpr (continuous_pi fun n => ?_)
    let x := denseSeq H n
    change Continuous fun u : U H => u.symm x
    refine continuous_iff_continuousAt.mpr fun u => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp ((eval (u.symm x)).tendsto u) ε hε] with v hv
    rw [← v.isometry.dist_eq, v.apply_symm_apply, dist_comm, ← u.apply_symm_apply x]
    simpa only [u.apply_symm_apply] using hv

scoped instance : MeasurableSpace (U H) := borel _
scoped instance : BorelSpace (U H) := ⟨rfl⟩

variable [MeasurableSpace H] [BorelSpace H]

theorem measurable {X : Type} [MeasurableSpace X] {f : X → U H}
    (hf : ∀ x, Measurable fun a => f a x) : Measurable f := by
  have hm : Measurable (sample ∘ f) := measurable_pi_lambda _ fun n => hf (denseSeq H n)
  refine measurable_of_isOpen fun s hs => ?_
  obtain ⟨t,ht,rfl⟩ := embedding.isInducing.isOpen_iff.mp hs
  exact hm ht.measurableSet

end Dynamics.JointRotation.Plane.Strong
