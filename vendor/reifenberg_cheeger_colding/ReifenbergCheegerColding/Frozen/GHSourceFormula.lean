--
module

public import ReifenbergCheegerColding.Metric.GHProperties

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- Source Definitions 4.11–4.12 as a single extended infimum formula. -/
theorem ghEDist_source_formula :
    ∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y],
    ghEDist X Y = sInf {d : ℝ≥0∞ |
      ∃ (Z : Type (max u v)) (m : MetricSpace Z), let _ := m
      ∃ (f : X → Z) (g : Y → Z), Isometry f ∧ Isometry g ∧
        d = ⨅ (r : ℝ), ⨅ (_ : 0 < r),
          ⨅ (_ : (∀ a ∈ range f, ∃ b ∈ range g, dist a b < r) ∧
            (∀ b ∈ range g, ∃ a ∈ range f, dist b a < r)),
            ENNReal.ofReal r} :=
--
by exact ReifenbergCheegerColding.ghEDist_eq_source
--
--
end ReifenbergCheegerColding
--
