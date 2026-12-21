module

public import RicciGeometry.Comparison.LimitVolumeBoundsUpper

/-!
# Model volume facts for the Bishop–Gromov package of the limit measure

With `V = volModel n (lvbK n)` the Bishop–Gromov model volume for `Ric ≥ −1` (`n ≥ 1`):

* `lvbVol_pos`, `continuous_lvbVol`;
* `unitBallVolume_mul_pow_le_lvbVol` — `ω_n sⁿ ≤ V(s)` (`V(n,0,s) ≤ V(n,κ,s)` for `κ ≤ 0`);
* `exists_lvbVol_three_le` — `V(3ε) ≤ C V(ε)` for small `ε` (a doubling constant);
* `tendsto_ofReal_lvbVol_shift` — continuity of `ε ↦ ofReal (V (a + b ε))` at `0`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

namespace RicciGeometry

open IntermediateCurvature

theorem lvbVol_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < volModel n (lvbK n) r :=
  volModel_pos hn (lvbK_nonpos hn) hr

theorem continuous_lvbVol (n : ℕ) : Continuous (volModel n (lvbK n)) :=
  continuous_volModel n _

theorem unitBallVolume_mul_pow_le_lvbVol {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    unitBallVolume n * s ^ n ≤ volModel n (lvbK n) s := by
  rw [← volModel_zero_curv_eq hn s]
  exact volModel_zero_le hn (lvbK_nonpos hn) hs

/-- Doubling-type constant of the model: `V(3ε) ≤ C V(ε)` for all small `ε > 0`. -/
theorem exists_lvbVol_three_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volModel n (lvbK n) (3 * ε) ≤ C * volModel n (lvbK n) ε := by
  obtain ⟨r₁, hr₁, hV⟩ := exists_volModel_le_one_add hn (η := 1) one_pos
  refine ⟨2 * 3 ^ n, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₁ / 3)] with ε hε
  have h1 := hV (3 * ε) (by linarith [hε.1]) (by linarith [hε.2])
  have h2 := unitBallVolume_mul_pow_le_lvbVol hn hε.1.le
  have hω : 0 ≤ (3 : ℝ) ^ n := by positivity
  calc volModel n (lvbK n) (3 * ε) ≤ (1 + 1) * (unitBallVolume n * (3 * ε) ^ n) := h1
    _ = 2 * 3 ^ n * (unitBallVolume n * ε ^ n) := by rw [mul_pow]; ring
    _ ≤ 2 * 3 ^ n * volModel n (lvbK n) ε := by gcongr

theorem tendsto_ofReal_lvbVol_shift (n : ℕ) (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (volModel n (lvbK n) (a + b * ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (volModel n (lvbK n) a))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (volModel n (lvbK n) (a + b * ε)) :=
    ENNReal.continuous_ofReal.comp ((continuous_lvbVol n).comp (by fun_prop))
  simpa using hc.tendsto 0

end RicciGeometry
