module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The normalized surface measure on the unit sphere of a finite-dimensional normed space

Infrastructure for Lemma 17.4 (Colding 1997).

For a finite-dimensional real normed space `V` with its Borel σ-algebra:

* `unitSphereMeasure V`: the normalized surface (cone) measure on the unit sphere
  `sphere (0 : V) 1`, i.e. Mathlib's `Measure.toSphere` of a Haar measure, divided by its total
  mass;
* `unitSphereMeasure_apply`: for **every** additive Haar measure `μ` on `V` and every measurable
  `s`, `σ(s) = μ((0,1) • s) / μ(B(0,1))` (so the definition does not depend on the Haar measure);
* `unitSphereMeasure_eq_smul_toSphere`: `σ = (μ.toSphere univ)⁻¹ • μ.toSphere` for every Haar `μ`;
* `unitSphereMeasure_univ`: total mass `1` when `V ≠ 0`;
* `map_unitSphereMeasure`: invariance under linear isometry equivalences `V ≃ₗᵢ W` (in
  particular `O(n)`-invariance, so the push-forward of the normalized sphere measure of `𝔼 n`
  under a linear isometry `𝔼 n ≃ T_qM` does not depend on the isometry).
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Measure
open scoped Pointwise ENNReal NNReal

namespace RicciGeometry

section General

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **normalized surface measure** on the unit sphere of `V`: the cone measure
`s ↦ μ((0,1) • s)` of a Haar measure `μ` (Mathlib's `Measure.toSphere`), normalized to total
mass `1`. -/
def unitSphereMeasure : Measure (sphere (0 : V) 1) :=
  ((addHaar : Measure V).toSphere univ)⁻¹ • (addHaar : Measure V).toSphere

variable {V}

/-- The normalized cone measure of any Haar measure, evaluated on a measurable set. -/
theorem smul_toSphere_apply [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {s : Set (sphere (0 : V) 1)} (hs : MeasurableSet s) :
    ((μ.toSphere univ)⁻¹ • μ.toSphere) s = μ (Ioo (0 : ℝ) 1 • ((↑) '' s)) / μ (ball 0 1) := by
  rw [smul_apply, smul_eq_mul, toSphere_apply_univ, toSphere_apply' μ hs]
  have hd0 : (Module.finrank ℝ V : ℝ≥0∞) ≠ 0 := by
    simp [Module.finrank_pos.ne']
  have hdt : (Module.finrank ℝ V : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt), div_eq_mul_inv]
  calc _ = ((Module.finrank ℝ V : ℝ≥0∞)⁻¹ * (Module.finrank ℝ V : ℝ≥0∞)) *
        (μ (Ioo (0 : ℝ) 1 • ((↑) '' s)) * (μ (ball 0 1))⁻¹) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hd0 hdt, one_mul]

/-- **Independence of the Haar measure**: for every additive Haar measure `μ` on `V` and every
measurable `s`, `σ(s) = μ((0,1) • s) / μ(B(0,1))`. -/
theorem unitSphereMeasure_apply [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {s : Set (sphere (0 : V) 1)} (hs : MeasurableSet s) :
    unitSphereMeasure V s = μ (Ioo (0 : ℝ) 1 • ((↑) '' s)) / μ (ball 0 1) := by
  rw [unitSphereMeasure, smul_toSphere_apply _ hs]
  have h := isAddLeftInvariant_eq_smul (addHaar : Measure V) μ
  set c := addHaarScalarFactor (addHaar : Measure V) μ
  have hc : (c : ℝ≥0∞) ≠ 0 := by
    simpa using (addHaarScalarFactor_pos_of_isAddHaarMeasure (addHaar : Measure V) μ).ne'
  rw [h, smul_apply, smul_apply, nnreal_smul_coe_apply, nnreal_smul_coe_apply,
    ENNReal.mul_div_mul_left _ _ hc ENNReal.coe_ne_top]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isEmpty_sphere_of_subsingleton [Subsingleton V] : IsEmpty (sphere (0 : V) 1) :=
  ⟨fun x ↦ by
    have h := x.2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim (x : V) 0, norm_zero] at h
    exact zero_ne_one h⟩

/-- `σ = (μ.toSphere univ)⁻¹ • μ.toSphere` for **every** additive Haar measure `μ` on `V`. -/
theorem unitSphereMeasure_eq_smul_toSphere (μ : Measure V) [μ.IsAddHaarMeasure] :
    unitSphereMeasure V = (μ.toSphere univ)⁻¹ • μ.toSphere := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have := isEmpty_sphere_of_subsingleton (V := V)
    ext s _
    simp [Set.eq_empty_of_isEmpty s]
  · ext s hs
    rw [unitSphereMeasure_apply μ hs, smul_toSphere_apply μ hs]

/-- The normalized sphere measure has total mass `1` (for `V ≠ 0`). -/
theorem unitSphereMeasure_univ [Nontrivial V] : unitSphereMeasure V univ = 1 := by
  rw [unitSphereMeasure, smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Ne, measure_univ_eq_zero]
  exact toSphere_ne_zero _

instance [Nontrivial V] : IsProbabilityMeasure (unitSphereMeasure V) :=
  ⟨unitSphereMeasure_univ⟩

end General

section Isometry

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The restriction of a linear isometry equivalence to the unit spheres. -/
def sphereMap (L : V ≃ₗᵢ[ℝ] W) (x : sphere (0 : V) 1) : sphere (0 : W) 1 :=
  ⟨L x, by rw [mem_sphere_zero_iff_norm, L.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩

@[simp] theorem coe_sphereMap (L : V ≃ₗᵢ[ℝ] W) (x : sphere (0 : V) 1) :
    (sphereMap L x : W) = L x := rfl

theorem continuous_sphereMap (L : V ≃ₗᵢ[ℝ] W) : Continuous (sphereMap L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

theorem preimage_Ioo_smul_image (L : V ≃ₗᵢ[ℝ] W) (s : Set (sphere (0 : W) 1)) :
    L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) = Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap L ⁻¹' s)) := by
  ext x
  simp only [mem_preimage, Set.mem_smul, mem_image]
  constructor
  · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, hxy⟩
    have hy' : L.symm (y : W) ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, L.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 y.2
    refine ⟨a, ha, _, ⟨⟨_, hy'⟩, ?_, rfl⟩, ?_⟩
    · have : sphereMap L ⟨_, hy'⟩ = y := Subtype.ext (by simp)
      rw [this]; exact hy
    · apply L.injective
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hxy]
  · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨a, ha, _, ⟨_, hy, rfl⟩, by rw [coe_sphereMap, ← map_smul, hxy]⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- **Invariance under linear isometries**: the push-forward of the normalized sphere measure of
`V` under a linear isometry equivalence `L : V ≃ₗᵢ W` is the normalized sphere measure of `W`.
In particular, the normalized sphere measure is `O(n)`-invariant. -/
theorem map_unitSphereMeasure (L : V ≃ₗᵢ[ℝ] W) :
    (unitSphereMeasure V).map (sphereMap L) = unitSphereMeasure W := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Subsingleton W := L.symm.toLinearEquiv.injective.subsingleton
    have := isEmpty_sphere_of_subsingleton (V := W)
    ext s _
    simp [Set.eq_empty_of_isEmpty s]
  have : Nontrivial W := L.symm.toLinearEquiv.surjective.nontrivial
  ext s hs
  have hm : Measurable (sphereMap L) := (continuous_sphereMap L).measurable
  have hE : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have : ((addHaar : Measure V).map L).IsAddHaarMeasure :=
    (L.toContinuousLinearEquiv).isAddHaarMeasure_map _
  rw [map_apply hm hs, unitSphereMeasure_apply (addHaar : Measure V) (hm hs),
    unitSphereMeasure_apply ((addHaar : Measure V).map L) hs, hE.map_apply, hE.map_apply,
    preimage_Ioo_smul_image, LinearIsometryEquiv.preimage_ball, map_zero]

/-- The push-forward of the normalized sphere measure under a linear isometry equivalence does not
depend on the isometry. -/
theorem map_unitSphereMeasure_eq (L L' : V ≃ₗᵢ[ℝ] W) :
    (unitSphereMeasure V).map (sphereMap L) = (unitSphereMeasure V).map (sphereMap L') := by
  rw [map_unitSphereMeasure, map_unitSphereMeasure]

end Isometry

end RicciGeometry
