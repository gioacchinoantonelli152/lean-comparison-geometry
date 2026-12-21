module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The pointwise algebra of Davies' energy inequality

A pure real inequality: with `E = e^ξ > 0`, `0 ≤ ψ ≤ 1`, `N = |∇v|`, `G = |∇E| ≤ E θ` (`θ = min (d(x, A)) ρ / (s₀ + τ)`),
`g = |∇ψ| ≤ c`, `θ ≤ θ'`:

`-2 E ψ² N² + 2 |v| ψ² G N + 4 |v| E ψ g N - v² ψ² E θ² / 2 ≤ E v² (2 θ' c + 2 c²)`.

The left side is the pointwise form of `-2 ⟨∇(v e^ξ ψ²), ∇v⟩ + v² ∂_τ ξ e^ξ ψ²` (the Hamilton-Jacobi
cancellation `∂_τ ξ + ½ |∇ξ|² = 0` is exact for the truncated weight) and the right side is the
`O(1/R)` cutoff error.
-/

@[expose] public section

namespace RicciGeometry

/-- The completed-square form of the energy estimate. -/
theorem davies_square_ineq (E ψ N G g v θ θ' c : ℝ) (hE : 0 < E) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    (hN : 0 ≤ N) (_hG : 0 ≤ G) (hGθ : G ≤ E * θ) (hθ : 0 ≤ θ) (hg : 0 ≤ g) (hgc : g ≤ c)
    (hθθ : θ ≤ θ') :
    -2 * E * ψ ^ 2 * N ^ 2 + 2 * |v| * ψ ^ 2 * G * N + 4 * |v| * E * ψ * g * N -
        v ^ 2 * ψ ^ 2 * E * θ ^ 2 / 2 ≤ E * v ^ 2 * (2 * θ' * c + 2 * c ^ 2) := by
  have hv : 0 ≤ |v| := abs_nonneg v
  set X := ψ * N with hX
  have hX0 : 0 ≤ X := mul_nonneg hψ0 hN
  set Y := |v| * ψ * θ with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hv hψ0) hθ
  set c1 := |v| * g with hc1
  have hc10 : 0 ≤ c1 := mul_nonneg hv hg
  -- the term with `G`
  have h1 : 2 * |v| * ψ ^ 2 * G * N ≤ 2 * E * Y * X := by
    have : 2 * |v| * ψ ^ 2 * G * N = (2 * |v| * ψ * X) * G := by rw [hX]; ring
    rw [this]
    have h2 : (2 * |v| * ψ * X) * G ≤ (2 * |v| * ψ * X) * (E * θ) :=
      mul_le_mul_of_nonneg_left hGθ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv) hψ0) hX0)
    calc _ ≤ _ := h2
      _ = 2 * E * Y * X := by rw [hY]; ring
  have h3 : 4 * |v| * E * ψ * g * N = 4 * E * c1 * X := by rw [hc1, hX]; ring
  have h4 : v ^ 2 * ψ ^ 2 * E * θ ^ 2 / 2 = E * Y ^ 2 / 2 := by
    rw [hY, mul_pow, mul_pow, sq_abs]; ring
  have h5 : -2 * E * ψ ^ 2 * N ^ 2 = -2 * E * X ^ 2 := by rw [hX]; ring
  have key : -2 * E * X ^ 2 + 2 * E * Y * X + 4 * E * c1 * X - E * Y ^ 2 / 2 ≤
      E * (2 * c1 * Y + 2 * c1 ^ 2) := by
    have : E * (2 * c1 * Y + 2 * c1 ^ 2) -
        (-2 * E * X ^ 2 + 2 * E * Y * X + 4 * E * c1 * X - E * Y ^ 2 / 2) =
        2 * E * (X - (Y + 2 * c1) / 2) ^ 2 := by ring
    nlinarith [mul_nonneg hE.le (sq_nonneg (X - (Y + 2 * c1) / 2))]
  have h6 : E * (2 * c1 * Y + 2 * c1 ^ 2) ≤ E * v ^ 2 * (2 * θ' * c + 2 * c ^ 2) := by
    have e1 : c1 * Y ≤ (|v| * c) * (|v| * θ') := by
      have hY' : Y ≤ |v| * θ' := by
        rw [hY]
        calc |v| * ψ * θ ≤ |v| * 1 * θ' :=
              mul_le_mul (mul_le_mul_of_nonneg_left hψ1 hv) hθθ hθ (by rw [mul_one]; exact hv)
          _ = |v| * θ' := by ring
      have hc1' : c1 ≤ |v| * c := mul_le_mul_of_nonneg_left hgc hv
      exact mul_le_mul hc1' hY' hY0 (mul_nonneg hv (hg.trans hgc))
    have e2 : c1 ^ 2 ≤ (|v| * c) ^ 2 := by
      have hc1' : c1 ≤ |v| * c := mul_le_mul_of_nonneg_left hgc hv
      exact pow_le_pow_left₀ hc10 hc1' 2
    have e3 : (|v| * c) * (|v| * θ') = v ^ 2 * (θ' * c) := by
      rw [show (|v| * c) * (|v| * θ') = |v| ^ 2 * (θ' * c) by ring, sq_abs]
    have e4 : (|v| * c) ^ 2 = v ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]
    have : 2 * c1 * Y + 2 * c1 ^ 2 ≤ v ^ 2 * (2 * θ' * c + 2 * c ^ 2) := by
      nlinarith [e1, e2, e3, e4]
    calc E * (2 * c1 * Y + 2 * c1 ^ 2) ≤ E * (v ^ 2 * (2 * θ' * c + 2 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left this hE.le
      _ = _ := by ring
  rw [h5, h4]
  calc -2 * E * X ^ 2 + 2 * |v| * ψ ^ 2 * G * N + 4 * |v| * E * ψ * g * N - E * Y ^ 2 / 2
      ≤ -2 * E * X ^ 2 + 2 * E * Y * X + 4 * E * c1 * X - E * Y ^ 2 / 2 := by
        rw [h3]; linarith
    _ ≤ E * (2 * c1 * Y + 2 * c1 ^ 2) := key
    _ ≤ _ := h6

end RicciGeometry
