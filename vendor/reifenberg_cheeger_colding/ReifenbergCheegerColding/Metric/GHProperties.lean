module

public import ReifenbergCheegerColding.Frozen.GHEDist
public import ReifenbergCheegerColding.Metric.Hausdorff

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- Every common metric ambient space gives an upper bound. The ambient
universe is arbitrary, independently of X and Y. -/
theorem ghEDist_le_hausdorffEDist {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    ghEDist X Y ≤ Metric.hausdorffEDist (range f) (range g) := by
  calc
    ghEDist X Y ≤ (GHCoupling.ofIsometries hf hg).hausdorffEDist :=
      iInf_le _ _
    _ = Metric.hausdorffEDist (range f) (range g) :=
      GHCoupling.hausdorffEDist_ofIsometries hf hg

/-- The converse universal property gives exact source equivalence: every
lower bound for genuine common ambient embeddings is below the coupling infimum. -/
theorem le_ghEDist {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {r : ℝ≥0∞}
    (h : ∀ (Z : Type (max u v)) (m : MetricSpace Z),
      let _ := m
      ∀ (f : X → Z) (g : Y → Z), Isometry f → Isometry g →
        r ≤ Metric.hausdorffEDist (range f) (range g)) :
    r ≤ ghEDist X Y := by
  apply le_iInf
  intro c
  obtain ⟨Z, m, f, g, hf, hg, heq⟩ := c.exists_metric_realization
  let _ := m
  rw [← heq]
  exact h Z m f g hf hg

/-- Exact infimum over genuine common metric ambient spaces, not a compact
specialization. The ambient carrier can be chosen in the sum universe. -/
theorem ghEDist_eq_sInf_ambient (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    ghEDist X Y = sInf {d : ℝ≥0∞ |
      ∃ (Z : Type (max u v)) (m : MetricSpace Z), let _ := m
      ∃ (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧
        d = Metric.hausdorffEDist (range f) (range g)} := by
  apply le_antisymm
  · apply le_sInf
    rintro d ⟨Z, m, f, g, hf, hg, rfl⟩
    let _ := m
    exact ghEDist_le_hausdorffEDist hf hg
  · refine le_ghEDist (X := X) (Y := Y) ?_
    intro Z m
    let _ := m
    dsimp only
    intro f g hf hg
    apply sInf_le
    exact ⟨Z, m, f, g, hf, hg, rfl⟩

/-- Source Definitions 4.11–4.12 as a single extended infimum formula. -/
theorem ghEDist_eq_source (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    ghEDist X Y = sInf {d : ℝ≥0∞ |
      ∃ (Z : Type (max u v)) (m : MetricSpace Z), let _ := m
      ∃ (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧
        d = ⨅ (r : ℝ), ⨅ (_ : 0 < r),
          ⨅ (_ : (∀ a ∈ range f, ∃ b ∈ range g, dist a b < r) ∧
            (∀ b ∈ range g, ∃ a ∈ range f, dist b a < r)),
            ENNReal.ofReal r} := by
  rw [ghEDist_eq_sInf_ambient]
  simp only [hausdorffEDist_eq_iInf_strict_dist]

end ReifenbergCheegerColding
