module

public import RicciGeometry.Liouville.ColdingLemma
public import RicciGeometry.Liouville.TangentMeasure

/-!
# Reduction of Liouville's theorem on `SM` to the tangent bundle

Part of the proof of Lemma 17.4. The **normalized geodesic
flow** `Φ̃_t(z) = Φ_{t/|z|}(z)` on `TM` (the flow of the field `X/|v|`, `X` the geodesic spray;
`Φ̃_t z = z` on the zero section) preserves `|z|` and satisfies `N ∘ Φ̃_t = φ_t ∘ N` on
`TM \ 0` (`N z = z/|z|`). With the cone formula `λ(A) = ω⁻¹ m(cone A)` this gives:

* `normalizedGeodesicFlow_preimage_coneSet`: `Φ̃_t⁻¹(cone A) = cone(φ_t⁻¹ A)`;
* **`liouvilleInvarianceInput_of_tangent`**: the invariance of `m` under `Φ̃_t`
  (`TangentLiouvilleInput`, Liouville's theorem on `TM`) implies the invariance of `λ` under `φ_t`
  (`LiouvilleInvarianceInput`);
* `lemma_17_4_of_tangentInvariance`: Lemma 17.4 conditional on `TangentLiouvilleInput`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure Bundle Manifold IntermediateCurvature Filter
open scoped ENNReal Manifold ContDiff Topology

namespace RicciGeometry

open scoped Liouville

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

local notation "TM" => TangentBundle 𝓘(ℝ, 𝔼 n) M

/-- The **normalized geodesic flow** `Φ̃_t(z) = Φ_{t/|z|}(z)` on `TM` (unit-speed
reparametrization of the geodesic flow on each sphere bundle; the identity on the zero section). -/
def normalizedGeodesicFlow (t : ℝ) (z : TM) : TM := geodesicFlow z (t / ‖z.2‖)

theorem norm_normalizedGeodesicFlow (t : ℝ) (z : TM) :
    ‖(normalizedGeodesicFlow t z).2‖ = ‖z.2‖ :=
  tnorm_geodesicFlow (E := 𝔼 n) z.proj z.2 _

theorem measurable_normalizedGeodesicFlow (t : ℝ) :
    Measurable (normalizedGeodesicFlow (n := n) (M := M) t) :=
  continuous_geodesicFlowUncurry.measurable.comp
    (measurable_id.prodMk (measurable_const.div continuous_norm_tangentBundle.measurable))

theorem normalizedGeodesicFlow_smul (t : ℝ) (p : M) (u : 𝔼 n)
    (hu : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ u = 1) {r : ℝ} (hr : 0 < r) :
    normalizedGeodesicFlow t (⟨p, r • u⟩ : TM) =
      ⟨(geodesicFlow (⟨p, u⟩ : TM) t).1, r • (geodesicFlow (⟨p, u⟩ : TM) t).2⟩ := by
  have hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (r • u) = r := by
    rw [tnorm_smul (E := 𝔼 n) p r u, hu, mul_one, abs_of_pos hr]
  have h := geodesicFlow_smul p u r (t / r)
  rw [mul_div_cancel₀ t hr.ne'] at h
  show geodesicFlow (⟨p, r • u⟩ : TM) (t / @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (r • u)) = _
  rw [hn]
  exact h

/-- `N ∘ Φ̃_t = φ_t ∘ N` on `TM \ 0`. -/
theorem normalizeTangent_normalizedGeodesicFlow (t : ℝ) (z : TM) (h : 0 < ‖z.2‖)
    (h' : 0 < ‖(normalizedGeodesicFlow t z).2‖) :
    normalizeTangent ⟨normalizedGeodesicFlow t z, h'⟩ =
      UnitTangentBundle.flow t (normalizeTangent ⟨z, h⟩) := by
  set r := ‖z.2‖ with hr
  set u : 𝔼 n := r⁻¹ • (z.2 : 𝔼 n) with hu
  have hu1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) z.proj) _ u = 1 :=
    (tnorm_smul (E := 𝔼 n) z.proj r⁻¹ z.2).trans
      (by rw [abs_inv, abs_of_pos h]; exact inv_mul_cancel₀ h.ne')
  have hz : z = (⟨z.proj, r • u⟩ : TM) :=
    tangentBundle_mk_congr (E := 𝔼 n) (u := z.2) rfl
      (by simp only [hu]; exact (smul_inv_smul₀ h.ne' (z.2 : 𝔼 n)).symm)
  set P := geodesicFlow (⟨z.proj, u⟩ : TM) t with hP
  have hP1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) P.1) _ P.2 = 1 :=
    (tnorm_geodesicFlow (E := 𝔼 n) z.proj u t).trans hu1
  have heq : normalizedGeodesicFlow t z = ⟨P.1, r • P.2⟩ :=
    (congrArg (normalizedGeodesicFlow t) hz).trans (normalizedGeodesicFlow_smul t z.proj u hu1 h)
  apply Subtype.ext
  have hF := congrArg (fun G : TM ↦ (⟨G.proj, ‖G.2‖⁻¹ • G.2⟩ : TM)) heq
  refine hF.trans ?_
  have hnorm : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) P.1) _ (r • P.2) = r :=
    (tnorm_smul (E := 𝔼 n) P.1 r P.2).trans (by rw [hP1, mul_one, abs_of_pos h])
  show (⟨P.1, (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) P.1) _ (r • P.2))⁻¹ • r • P.2⟩ : TM) = P
  refine tangentBundle_mk_congr (E := 𝔼 n) rfl ?_
  rw [hnorm]
  exact inv_smul_smul₀ h.ne' (P.2 : 𝔼 n)

omit [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M] in
theorem mem_coneSet_iff' {A : Set (UnitTangentBundle n M)} {z : TM} :
    z ∈ coneSet A ↔ ∃ h : 0 < ‖z.2‖, ‖z.2‖ < 1 ∧ normalizeTangent ⟨z, h⟩ ∈ A :=
  mem_coneSet_iff (q := z.proj) (v := z.2)

/-- `Φ̃_t⁻¹(cone A) = cone(φ_t⁻¹ A)`. -/
theorem normalizedGeodesicFlow_preimage_coneSet (t : ℝ) (A : Set (UnitTangentBundle n M)) :
    normalizedGeodesicFlow t ⁻¹' coneSet A = coneSet (UnitTangentBundle.flow t ⁻¹' A) := by
  ext z
  rw [mem_preimage, mem_coneSet_iff', mem_coneSet_iff']
  have hN := norm_normalizedGeodesicFlow t z
  constructor
  · rintro ⟨h, h1, h2⟩
    have hz : 0 < ‖z.2‖ := by rw [← hN]; exact h
    refine ⟨hz, by rw [← hN]; exact h1, ?_⟩
    rw [mem_preimage, ← normalizeTangent_normalizedGeodesicFlow t z hz h]
    exact h2
  · rintro ⟨h, h1, h2⟩
    have h' : 0 < ‖(normalizedGeodesicFlow t z).2‖ := by rw [hN]; exact h
    refine ⟨h', by rw [hN]; exact h1, ?_⟩
    rw [normalizeTangent_normalizedGeodesicFlow t z h h']
    exact h2

variable [MeasurableSpace M] [BorelSpace M]

variable (n M) in
/-- **Liouville's theorem on `TM`** (input): the measure `m = ∫ Leb_{g_q} dμ` is invariant under
the normalized geodesic flow. -/
def TangentLiouvilleInput [SecondCountableTopology M] (μ : Measure M) : Prop :=
  ∀ t : ℝ, (tangentMeasure n μ).map (normalizedGeodesicFlow t) = tangentMeasure n μ

/-- **Reduction**: Liouville's theorem on `TM` implies the invariance of the Liouville measure on
`SM` under the geodesic flow (`n ≥ 1`). -/
theorem liouvilleInvarianceInput_of_tangent [SecondCountableTopology M] (hn : n ≠ 0)
    {μ : Measure M} (h : TangentLiouvilleInput n M μ) : LiouvilleInvarianceInput n M μ := by
  intro t
  ext A hA
  rw [map_apply (UnitTangentBundle.measurable_flow t) hA,
    liouvilleMeasure_eq_cone hn μ (UnitTangentBundle.measurable_flow t hA),
    liouvilleMeasure_eq_cone hn μ hA, ← normalizedGeodesicFlow_preimage_coneSet,
    ← map_apply (measurable_normalizedGeodesicFlow t) (measurableSet_coneSet hA), h t]

/-- **Lemma 17.4**, conditional on Liouville's theorem on `TM` (`TangentLiouvilleInput`). -/
theorem lemma_17_4_of_tangentInvariance [SecondCountableTopology M] (hn : n ≠ 0)
    {μ : Measure M} (hμ : IsRiemannianVolume n M μ) (hinv : TangentLiouvilleInput n M μ)
    (p : M) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ f) {ℓ r t : ℝ} (hℓ : 0 < ℓ)
    (hr : 0 < r) (ht : t ∈ Icc 0 ℓ) :
    (liouvilleMeasure n μ (sphereBall n p (ENNReal.ofReal r)))⁻¹ *
        ∫⁻ w in sphereBall n p (ENNReal.ofReal r),
          ENNReal.ofReal |deriv (fun s ↦ f (w.geodesic s)) t -
            (f (w.geodesic ℓ) - f (w.geodesic 0)) / ℓ| ∂liouvilleMeasure n μ ≤
      ENNReal.ofReal (2 * ℓ) / μ (eball p (ENNReal.ofReal r)) *
        ∫⁻ y in eball p (ENNReal.ofReal (r + ℓ)), hessNormE (𝔼 n) f y ∂μ :=
  lemma_17_4_of_invariance hn hμ (liouvilleInvarianceInput_of_tangent hn hinv) p hf hℓ hr ht

end RicciGeometry
