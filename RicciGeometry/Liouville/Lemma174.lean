module

public import RicciGeometry.Liouville.LocalInvariance

/-!
# Lemma 17.4 (Colding 1997), unconditional

Lecture notes, Lemma 17.4 (p. 108; proof p. 109), formal reading: `n ≥ 1`, `|∇²f|` the Hilbert–Schmidt norm `hessNormE`, lower Lebesgue integrals, `M` complete, `λ` the Liouville measure. Liouville's theorem
(`TangentLiouvilleInput`) is now proved (`tangentLiouvilleLocal`, `tangentLiouvilleInput_of_local`),
so the lemma holds without inputs:

* **`lemma_17_4`**: second countable `M`;
* **`lemma_17_4_of_connected`**: connected `M` (second countability derived).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature
open scoped ENNReal Manifold ContDiff Topology

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Liouville's theorem on `TM`**: the measure `m = ∫ Leb_{g_q} dVol(q)` is invariant under the
normalized geodesic flow. -/
theorem tangentLiouville_invariant [SecondCountableTopology M] {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : TangentLiouvilleInput n M μ :=
  tangentLiouvilleInput_of_local (tangentLiouvilleLocal hμ)

/-- **Liouville's theorem on `SM`**: the Liouville measure is invariant under the geodesic flow
(`n ≥ 1`). -/
theorem liouville_invariant [SecondCountableTopology M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : LiouvilleInvarianceInput n M μ :=
  liouvilleInvarianceInput_of_tangent hn (tangentLiouville_invariant hμ)

/-- **Lemma 17.4 (Colding 1997)**, as printed (normalized form): for `p ∈ M`, `f ∈ C^∞(M)`,
`ℓ, r > 0`, `0 ≤ t ≤ ℓ`,
`(1/λ(SB_r(p))) ∫_{SB_r(p)} |(f∘γ_w)′(t) − (f(γ_w ℓ) − f(γ_w 0))/ℓ| dλ(w)
  ≤ (2ℓ/Vol(B_r(p))) ∫_{B_{r+ℓ}(p)} |∇²f| dVol`.
Complete, second countable `M` of dimension `n ≥ 1`. -/
theorem lemma_17_4 [SecondCountableTopology M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f)
    {ℓ r t : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (ht : t ∈ Icc 0 ℓ) :
    (liouvilleMeasure n μ (sphereBall n p (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
          ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
            (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
      ENNReal.ofReal (2 * ℓ) / μ (eball p (ENNReal.ofReal r)) *
        ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ :=
  lemma_17_4_of_tangentInvariance hn hμ (tangentLiouville_invariant hμ) p hf hℓ hr ht

/-- **Lemma 17.4** for **connected** complete `M` (second countability, needed for the Liouville
measure, is derived). -/
theorem lemma_17_4_of_connected [ConnectedSpace M] (hn : n ≠ 0) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) :
    letI := secondCountableTopology_of_connected (n := n) M
    ∀ (p : M) {f : M → ℝ}, ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f →
      ∀ {ℓ r t : ℝ}, 0 < ℓ → 0 < r → t ∈ Icc 0 ℓ →
      (liouvilleMeasure n μ (sphereBall n p (ENNReal.ofReal r)))⁻¹ *
          ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
            ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
              (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
        ENNReal.ofReal (2 * ℓ) / μ (eball p (ENNReal.ofReal r)) *
          ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ := by
  have := secondCountableTopology_of_connected (n := n) M
  intro p f hf ℓ r t hℓ hr ht
  exact lemma_17_4 hn hμ p hf hℓ hr ht

end RicciGeometry
