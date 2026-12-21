module

public import IntermediateCurvature.Statement.IntermediateCurvatureGE
public import IntermediateCurvature.Statement.IntermediateCurvatureGEFrames
public import IntermediateCurvature.Statement.RicciGE
public import IntermediateCurvature.Foundations.Curvature
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The curvature notions through the algebraic curvature tensor

`riemannCurvature x` is (definitionally) the algebraic curvature tensor `curvTensor x` of
`Foundations/Curvature.lean`, so the Definition 1.1 sum `intermediateSum` is the algebraic
`defSum`. This gives the certificate `riemannCurvature_apply` (tensoriality), the
well-definedness of `C_r(W)`, `2 C_{n-1} = Scal`, `C_1 = Ric`, and the plane/frame equivalence.
-/

@[expose] public section

noncomputable section

open Bundle Manifold FiberBundle VectorField Module
open scoped RealInnerProductSpace ContDiff Manifold

universe u

namespace IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

lemma riemannCurvature_eq_curvTensor (x : M) (u v w : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    riemannCurvature x u v w = curvTensor (E := 𝔼 n) x u v w := rfl

/-- Tensoriality of `riemannCurvature`: on fields `C²` at `x` it is the field formula. -/
theorem riemannCurvature_eq_curvField (x : M) {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, 𝔼 n) y}
    (hX : CMDiffAt 2 (T% X) x) (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    riemannCurvature x (X x) (Y x) (Z x) = curvField M X Y Z x :=
  (curvField_eq_curvVec hX hY hZ).symm

lemma intermediateSum_eq_defSum (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) (r : ℕ) :
    intermediateSum x e r = defSum (curvTensor (E := 𝔼 n) x) e r := rfl

/-- Well-definedness of `C_r(W)`. -/
theorem intermediateSum_eq_of_isAdaptedBasis_riem {x : M}
    {W : Submodule ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)} {r : ℕ}
    {e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)}
    (he : IsAdaptedBasis e W r) (he' : IsAdaptedBasis e' W r) :
    intermediateSum x e r = intermediateSum x e' r := by
  rw [intermediateSum_eq_defSum, intermediateSum_eq_defSum]
  exact defSum_eq_of_adapted (curvTensor (E := 𝔼 n) x) he he'

/-- `2 C_{n-1} = Scal`. -/
theorem two_mul_intermediateSum_top_riem (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x)) :
    2 * intermediateSum x e (n - 1) =
      ∑ a, ∑ b, ⟪riemannCurvature x (e a) (e b) (e b), e a⟫ := by
  rw [intermediateSum_eq_defSum, two_mul_defSum_top]
  rfl

/-- The sum in `RicciGE` is the Ricci curvature. -/
lemma sum_inner_riemannCurvature_eq_ricci (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) x))
    (v : TangentSpace 𝓘(ℝ, 𝔼 n) x) :
    ∑ i, ⟪riemannCurvature x v (e i) (e i), v⟫ = (curvTensor (E := 𝔼 n) x).ricci v v := by
  rw [(curvTensor (E := 𝔼 n) x).ricci_self_eq_sum_sect e]
  rfl

/-- An orthonormal basis whose first vector is a prescribed unit vector (by a reflection). -/
lemma exists_orthonormalBasis_first {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hn : 1 ≤ n) (e : OrthonormalBasis (Fin n) ℝ F) {u : F}
    (hu : ‖u‖ = 1) : ∃ f : OrthonormalBasis (Fin n) ℝ F, f ⟨0, hn⟩ = u := by
  refine ⟨e.map (Submodule.reflection (ℝ ∙ (e ⟨0, hn⟩ - u))ᗮ), ?_⟩
  rw [OrthonormalBasis.map_apply]
  exact Submodule.reflection_sub (by rw [e.orthonormal.1, hu])

/-- `C_1 = Ric`. -/
theorem intermediateCurvatureGE_one_iff_riem (hn : 1 ≤ n) (k : ℝ) :
    IntermediateCurvatureGE n M 1 k ↔ RicciGE n M k := by
  constructor
  · intro h x e v
    rw [sum_inner_riemannCurvature_eq_ricci x e v]
    by_cases hv : v = 0
    · subst hv
      have : (curvTensor (E := 𝔼 n) x).ricci 0 0 = 0 := by
        rw [(curvTensor (E := 𝔼 n) x).ricci_eq_sum e]; simp
      simp [this]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    set u := ‖v‖⁻¹ • v with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    have hvu : v = ‖v‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hvn, one_smul]
    obtain ⟨f, hf⟩ := exists_orthonormalBasis_first hn e hu1
    have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu1]; exact one_ne_zero
    have hW : finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu0
    have hadapt : IsAdaptedBasis f (ℝ ∙ u) 1 := by
      intro a
      refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · have : a = ⟨0, hn⟩ := Fin.ext (by show a.val = 0; omega)
        rw [this, hf]; exact Submodule.mem_span_singleton_self u
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hf,
          orthonormal_iff_ite.mp f.orthonormal, ite_eq_right]
        intro h; rw [← h] at ha; simp at ha
    have hk := h x (ℝ ∙ u) hW f hadapt
    rw [intermediateSum_eq_defSum, defSum_one _ hn, hf] at hk
    rw [hvu, ricci_smul_smul, norm_smul, norm_norm, hu1, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
  · intro h x W _ e _
    have hk := h x e (e ⟨0, hn⟩)
    rw [sum_inner_riemannCurvature_eq_ricci x e, e.orthonormal.1, one_pow, mul_one] at hk
    rw [intermediateSum_eq_defSum, defSum_one _ hn]
    exact hk

/-- The plane formulation is equivalent to the frame formulation. -/
theorem intermediateCurvatureGE_iff_frames_riem (r : ℕ) (hr : r ≤ n) (k : ℝ) :
    IntermediateCurvatureGE n M r k ↔ IntermediateCurvatureGEFrames n M r k := by
  constructor
  · intro h x e
    set g : Fin r → TangentSpace 𝓘(ℝ, 𝔼 n) x := fun i ↦ e (Fin.castLE hr i) with hg
    have hgi : LinearIndependent ℝ g :=
      e.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hr)
    set W := Submodule.span ℝ (Set.range g)
    have hW : finrank ℝ W = r := by rw [finrank_span_eq_card hgi, Fintype.card_fin]
    refine h x W hW e fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have : e a = g ⟨a.val, ha⟩ := by simp only [hg]; congr 1
      rw [this]; exact Submodule.subset_span (Set.mem_range_self _)
    · have hle : W ≤ (ℝ ∙ e a)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
          orthonormal_iff_ite.mp e.orthonormal, ite_eq_right]
        intro hai
        have := congrArg Fin.val hai
        simp only [Fin.val_castLE] at this
        omega
      rw [Submodule.mem_orthogonal]
      intro w hw
      have := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hw)
      rw [real_inner_comm]; exact this
  · intro h x W _ e _
    exact h x e

end IntermediateCurvature
