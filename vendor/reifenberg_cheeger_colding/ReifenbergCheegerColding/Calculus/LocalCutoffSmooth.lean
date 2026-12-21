module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support

public section
open scoped ContDiff
open Filter Topology
namespace ReifenbergCheegerColding

/-- Multiplication by a smooth cutoff needs regularity of the other factor
only on the cutoff's closed support. Values elsewhere may be arbitrary. -/
theorem contDiff_smul_of_contDiffAt_on_tsupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} (χ : E → ℝ) (u : E → F)
    (hχ : ContDiff ℝ k χ)
    (hu : ∀ x ∈ tsupport χ, ContDiffAt ℝ k u x) :
    ContDiff ℝ k (fun x => χ x • u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hu x hx)
  · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_smul]

end ReifenbergCheegerColding
