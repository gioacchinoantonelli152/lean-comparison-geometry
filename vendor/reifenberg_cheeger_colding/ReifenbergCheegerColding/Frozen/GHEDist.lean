module

public import ReifenbergCheegerColding.Metric.GHCoupling

@[expose] public section

open Set Metric
open scoped ENNReal

universe u v w

namespace ReifenbergCheegerColding

/-- Extended Gromov--Hausdorff distance. The coupling formula is exactly
source-equivalent by pullback and metric separation, with no compactness
hypothesis and no multiplicative approximation error. -/
noncomputable def ghEDist (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  ⨅ c : GHCoupling X Y, c.hausdorffEDist

end ReifenbergCheegerColding
