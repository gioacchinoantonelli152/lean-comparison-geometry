module

public import RicciGeometry.Manifold.OpenVolume
public import RicciGeometry.Manifold.OpenCurvature
public import RicciGeometry.Comparison.BishopGromovAllK
public import RicciGeometry.Comparison.DoublingManifold

/-!
# Bishop–Gromov and doubling without connectedness

The volume comparison results of `RicciGeometry.Comparison.BishopGromovAllK` and the doubling
results of `RicciGeometry.Comparison.DoublingManifold` assume `[ConnectedSpace M]`. Here that
hypothesis is removed, by applying the connected versions to the connected component `C` of the
centre `p` (`OpenSubset.componentOpens`), which is a complete connected Riemannian manifold
(`instIsRiemannianManifoldComponent`) with the same Ricci lower bound (`ricciGE_restrict`) and
Riemannian volume `μ.comap Subtype.val` (`isRiemannianVolume_comap`); balls of `C` centred at `p`
are balls of `M` (points at finite distance are in the same component), with the same measure
(`comap_eball_component`, `comap_closedEBall_component`).

* Lecture notes, Thm 8.5(iii): `antitoneOn_measure_eball_div_volModel_all`,
  `measure_eball_le_volModel_all`, `measure_closedEBall_le_volModel_all`;
* `measure_eball_le_div_mul_of_dim_one_all`, `measure_eball_two_mul_le`;
* Lecture notes, Thm 9.5(i)–(ii): `exists_measure_eball_two_mul_le`, `exists_finset_cover`;
* Definitions 9.2–9.3: `isLocallyDoubling_of_ricciGE`, `isLocallyMetricallyDoubling_of_ricciGE`.

All hypotheses are those of the connected versions, minus `ConnectedSpace M`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Manifold Bundle
open scoped ENNReal Manifold ContDiff Real

universe u

namespace RicciGeometry

open IntermediateCurvature OpenSubset

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Euclidean space is locally connected (a shortcut for instance search on the model space). -/
local instance instLocallyConnectedSpaceEuclidean (n : ℕ) : LocallyConnectedSpace (𝔼 n) :=
  inferInstance

section BishopGromov

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Relative volume comparison (Bishop–Gromov), every `κ`, `M` not necessarily connected.**
Under `Ric ≥ m κ`, the ratio `r ↦ μ(B_r(p)) / V_κ(r)` is nonincreasing on `(0, T_κ)`,
`T_κ = π / √κ` (`κ > 0`), `∞` (`κ ≤ 0`). -/
theorem antitoneOn_measure_eball_div_volModel_all [CompleteSpace M]
    (hm : 0 < m) {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) :
    AntitoneOn (fun r ↦ μ (Metric.eball p (ENNReal.ofReal r)) /
      ENNReal.ofReal (volModel (m + 1) κ r)) {r | 0 < r ∧ (κ ≤ 0 ∨ r < π / √κ)} := by
  intro r hr s hs hrs
  have h := antitoneOn_measure_eball_div_volModel_anyK hm
    (ricciGE_restrict (componentOpens (𝔼 (m + 1)) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 (m + 1)) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ hr hs hrs
  simp only at h ⊢
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 (m + 1)), comap_eball_component _ 𝓘(ℝ, 𝔼 (m + 1))] at h

/-- **Absolute Bishop bound, every `κ`, `M` not necessarily connected.** Under `Ric ≥ m κ`:
`μ(B_r(p)) ≤ V_κ(r)` for `0 ≤ r` with `κ ≤ 0` or `r ≤ π / √κ`. -/
theorem measure_eball_le_volModel_all [CompleteSpace M] (hm : 0 < m)
    {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 ≤ r)
    (hrκ : κ ≤ 0 ∨ r ≤ π / √κ) :
    μ (Metric.eball p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel (m + 1) κ r) := by
  have h := measure_eball_le_volModel_anyK hm
    (ricciGE_restrict (componentOpens (𝔼 (m + 1)) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 (m + 1)) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ hr hrκ
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 (m + 1))] at h

/-- **Absolute Bishop bound, closed balls, every `κ`, `M` not necessarily connected.** Under
`Ric ≥ m κ`: `μ(B̄_r(p)) ≤ V_κ(r)` for `0 ≤ r` with `κ ≤ 0` or `r < π / √κ`. -/
theorem measure_closedEBall_le_volModel_all [CompleteSpace M] (hm : 0 < m)
    {κ : ℝ} (hRic : RicciGE (m + 1) M (m * κ)) {μ : Measure M}
    (hμ : IsRiemannianVolume (m + 1) M μ) (p : M) {r : ℝ} (hr : 0 ≤ r)
    (hrκ : κ ≤ 0 ∨ r < π / √κ) :
    μ (Metric.closedEBall p (ENNReal.ofReal r)) ≤ ENNReal.ofReal (volModel (m + 1) κ r) := by
  have h := measure_closedEBall_le_volModel_anyK hm
    (ricciGE_restrict (componentOpens (𝔼 (m + 1)) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 (m + 1)) p) hμ)
    ⟨p, mem_componentOpens _ p⟩ hr hrκ
  rwa [comap_closedEBall_component _ 𝓘(ℝ, 𝔼 (m + 1)) μ p ENNReal.ofReal_ne_top] at h

end BishopGromov

section Doubling

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

section Measure

variable [MeasurableSpace M] [BorelSpace M]

/-- **Dimension one, comparable radii, `M` not necessarily connected**:
`μ(B_{ρ₂}(x)) ≤ (ρ₂/ρ₁) μ(B_{ρ₁}(x))` for `0 < ρ₁ ≤ ρ₂` (no curvature hypothesis). -/
theorem measure_eball_le_div_mul_of_dim_one_all [CompleteSpace M] (hn : n = 1)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (x : M) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁)
    (h₁₂ : ρ₁ ≤ ρ₂) :
    μ (eball x (ENNReal.ofReal ρ₂)) ≤
      ENNReal.ofReal (ρ₂ / ρ₁) * μ (eball x (ENNReal.ofReal ρ₁)) := by
  have h := measure_eball_le_div_mul_of_dim_one hn
    (isRiemannianVolume_comap (componentOpens (𝔼 n) x) hμ) ⟨x, mem_componentOpens _ x⟩ h₁ h₁₂
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 n), comap_eball_component _ 𝓘(ℝ, 𝔼 n)] at h

/-- **Doubling at every scale `r ≤ R`, `M` not necessarily connected.** Under `Ric ≥ (n − 1)k`,
`k ≤ 0`, `n ≥ 1`: `μ(B_{2r}(p)) ≤ doublingConst n k R · μ(B_r(p))` for `0 < r ≤ R`. -/
theorem measure_eball_two_mul_le [CompleteSpace M] (hn : 1 ≤ n)
    {k : ℝ} (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ (eball p (ENNReal.ofReal (2 * r))) ≤
      ENNReal.ofReal (doublingConst n k R) * μ (eball p (ENNReal.ofReal r)) := by
  have h := measure_eball_two_mul_le_of_connected hn hk
    (ricciGE_restrict (componentOpens (𝔼 n) p) hRic)
    (isRiemannianVolume_comap (componentOpens (𝔼 n) p) hμ) ⟨p, mem_componentOpens _ p⟩ hr hrR
  rwa [comap_eball_component _ 𝓘(ℝ, 𝔼 n), comap_eball_component _ 𝓘(ℝ, 𝔼 n)] at h

end Measure

end Doubling

/-- **Theorem 9.5(i)** (lecture notes, p. 52). Given `n ≥ 1`, `k ≤ 0`, `R > 0`, there is
`C = C(n, k, R)` such that for every complete Riemannian `n`-manifold `M` with `Ric ≥ (n − 1)k` and
Riemannian volume `μ`, `μ(B_{2r}(p)) ≤ C μ(B_r(p))` for every `p ∈ M` and `0 < r < R`. -/
theorem exists_measure_eball_two_mul_le (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : k ≤ 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
      IsRiemannianVolume n M μ → RicciGE n M (((n : ℝ) - 1) * k) →
      ∀ p : M, ∀ r : ℝ, 0 < r → r < R →
        μ (eball p (ENNReal.ofReal (2 * r))) ≤
          ENNReal.ofReal C * μ (eball p (ENNReal.ofReal r)) := by
  -- `R > 0` is a hypothesis of the notes; the proof does not need it.
  have _hR := hR
  exact ⟨doublingConst n k R, fun M _ _ _ _ _ _ _ _ _ μ hμ hRic p r hr hrR ↦
    measure_eball_two_mul_le hn hk hRic hμ p hr hrR.le⟩

/-- **Theorem 9.5(ii)** (lecture notes, p. 52). Given `n ≥ 1`, `k ≤ 0`, `R > 0`, there is
`C = C(n, k, R)` such that for every complete Riemannian `n`-manifold `M` with `Ric ≥ (n − 1)k`,
every ball `B_r(x) ⊆ M` with `0 < r < R` is covered by at most `C` balls of radius `r/2`. -/
theorem exists_finset_cover (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : k ≤ 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (M : Type u) [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
      [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M],
      RicciGE n M (((n : ℝ) - 1) * k) →
      ∀ x : M, ∀ r : ℝ, 0 < r → r < R → ∃ s : Finset M, (s.card : ℝ) ≤ C ∧
        eball x (ENNReal.ofReal r) ⊆ ⋃ y ∈ s, eball y (ENNReal.ofReal (r / 2)) := by
  obtain ⟨C, hC⟩ := exists_finset_cover_of_connected.{u} n hn k hk R hR
  refine ⟨C, fun M _ _ _ _ _ _ _ hRic x r hr hrR ↦ ?_⟩
  obtain ⟨s, hs, hcov⟩ := hC (componentOpens (𝔼 n) x)
    (ricciGE_restrict (componentOpens (𝔼 n) x) hRic) ⟨x, mem_componentOpens _ x⟩ r hr hrR
  refine ⟨s.map (Function.Embedding.subtype _), by simpa using hs, fun z hz ↦ ?_⟩
  have hz' : edist x z ≠ ⊤ := by
    rw [edist_comm]
    exact ne_top_of_lt (Metric.mem_eball.1 hz)
  have hzC : z ∈ componentOpens (𝔼 n) x :=
    mem_connectedComponent_of_edist_ne_top (I := 𝓘(ℝ, 𝔼 n)) hz'
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov (show (⟨z, hzC⟩ : componentOpens (𝔼 n) x) ∈
    eball ⟨x, mem_componentOpens _ x⟩ (ENNReal.ofReal r) from hz))
  exact mem_iUnion₂.2 ⟨y.1, Finset.mem_map_of_mem _ hy, hzy⟩

section Consequences

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- A complete Riemannian `n`-manifold with `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`, is locally
doubling for its Riemannian volume (Definition 9.2). -/
theorem isLocallyDoubling_of_ricciGE [MeasurableSpace M] [BorelSpace M] (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≤ 0) (hRic : RicciGE n M (((n : ℝ) - 1) * k)) {μ : Measure M}
    (hμ : IsRiemannianVolume n M μ) : IsLocallyDoubling μ := fun R _ ↦
  ⟨doublingConst n k R, fun p _ hr hrR ↦
    measure_eball_two_mul_le hn hk hRic hμ p hr hrR.le⟩

/-- A complete Riemannian `n`-manifold with `Ric ≥ (n − 1)k`, `k ≤ 0`, `n ≥ 1`, is locally
metrically doubling (Definition 9.3). -/
theorem isLocallyMetricallyDoubling_of_ricciGE (hn : 1 ≤ n) {k : ℝ} (hk : k ≤ 0)
    (hRic : RicciGE n M (((n : ℝ) - 1) * k)) : IsLocallyMetricallyDoubling M := fun R hR ↦ by
  obtain ⟨C, hC⟩ := exists_finset_cover.{u} n hn k hk R hR
  exact ⟨C, hC M hRic⟩

end Consequences

end RicciGeometry
