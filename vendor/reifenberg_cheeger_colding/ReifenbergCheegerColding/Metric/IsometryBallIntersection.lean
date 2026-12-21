module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section
namespace ReifenbergCheegerColding

/-- An actual surjective isometry with displacement at zero below `17t`
has an actual point of the `8t` ball whose image lies in the `9t` ball.
This supplies the precise window witness used by the cocycle induction. -/
theorem exists_mem_ball_image_mem_ball_of_isometry_zero_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E ≃ᵢ E) (t : ℝ) (hF : ‖F 0‖ < 17 * t) :
    ∃ x ∈ Metric.ball (0 : E) (8 * t), F x ∈ Metric.ball (0 : E) (9 * t) := by
  let w : E := (9 / 17 : ℝ) • F 0
  have hw : ‖w‖ = (9 / 17 : ℝ) * ‖F 0‖ := by
    simp only [w, norm_smul]
    norm_num
  have hsub : w - F 0 = (-8 / 17 : ℝ) • F 0 := by
    dsimp [w]
    calc
      (9 / 17 : ℝ) • F 0 - F 0 = ((9 / 17 : ℝ) - 1) • F 0 := by
        rw [sub_smul, one_smul]
      _ = (-8 / 17 : ℝ) • F 0 := by norm_num
  have hd : dist w (F 0) = (8 / 17 : ℝ) * ‖F 0‖ := by
    rw [dist_eq_norm, hsub, norm_smul]
    norm_num
  refine ⟨F.symm w, ?_, ?_⟩
  · rw [Metric.mem_ball, ← F.dist_eq, F.apply_symm_apply, hd]
    linarith
  · rw [F.apply_symm_apply, Metric.mem_ball, dist_zero_right, hw]
    linarith

end ReifenbergCheegerColding
