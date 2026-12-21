--
module

public import ReifenbergCheegerColding.Local.EuclideanRigidity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section
open Metric
namespace ReifenbergCheegerColding

theorem exists_isometry_close_of_ball_distortion :
    ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ (t δ : ℝ) (ht : 0 < t), 0 < δ → δ < 1 →
      ∀ f : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t → EuclideanSpace ℝ (Fin n),
        (∀ x y, |dist (f x) (f y) - dist x y| < δ * t) →
        ∃ I : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
          I 0 = f ⟨0, Metric.mem_ball_self ht⟩ ∧
          ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t,
            dist (I (x : EuclideanSpace ℝ (Fin n))) (f x) ≤ C * δ * t :=
--
by exact ReifenbergCheegerColding.euclidean_ball_rigidity_proof
--
--

end ReifenbergCheegerColding
--
