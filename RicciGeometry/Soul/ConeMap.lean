module

public import RicciGeometry.Soul.Submanifold
public import IntermediateCurvature.Geometry.ExpLocalInverse

/-!
# The cone map of Lemma 13.7

Lecture notes, Lemma 13.7, pp. 74-75 (items 2, 4: the cone `exp_z(λ exp_z⁻¹ φ(w))`).

For `z ∈ M`, a map `φ : 𝔼 j → M` (a local parametrization of a `j`-submanifold) and a choice
`V : M → T_zM ≅ 𝔼 n` of preimages under `exp_z` (a local inverse, `exists_expMap_localInverse`), the
cone map is `Ψ(λ, w) = exp_z(λ V(φ(w)))`, a map `ℝ × 𝔼 j → M`.

* `coneMap` -- the definition; `coneMap_eq_geodesic` (the rays `λ ↦ Ψ(λ, w)` are the geodesics
  from `z`), `coneMap_one_of` (`Ψ(1, w) = φ(w)` where `V` inverts `exp_z`);
* `contMDiffAt_coneMap` -- `Ψ` is `C^∞` at `(s, w₀)` when `V ∘ φ` is `C^∞` at `w₀`;
* `hasMFDerivAt_coneMap` -- its differential at `(s, w₀)` from the differential of `V ∘ φ`;
* `exists_coneMap` -- at a point `φ(w₀) = exp_z(v)` where `D exp_z(v)` is injective: a local inverse
  `V` with `Ψ(1, ·) = φ` near `w₀`, `Ψ` smooth at `(1, w₀)`, and
  `D Ψ(1, w₀)(μ, ξ) = μ · D exp_z(v)[v] + Dφ(w₀) ξ` (`coneDeriv`);
* `injective_coneDeriv_iff` -- for injective `Dφ(w₀)`, `D Ψ(1, w₀)` is injective iff the radial
  velocity `D exp_z(v)[v]` is not in the range of `Dφ(w₀)`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M] [CompleteSpace M]

/-- The cone map `Ψ(λ, w) = exp_z(λ V(φ(w)))`. -/
def coneMap {j : ℕ} (z : M) (V : M → 𝔼 n) (φ : (𝔼 j) → M) (p : ℝ × 𝔼 j) : M :=
  expMap (E := 𝔼 n) z (p.1 • V (φ p.2) : 𝔼 n)

/-- The differential of the cone map at `λ = 1`: `(μ, ξ) ↦ μ R + L ξ`. -/
def coneDeriv {j : ℕ} (R : 𝔼 n) (L : (𝔼 j) →L[ℝ] (𝔼 n)) : (ℝ × 𝔼 j) →L[ℝ] (𝔼 n) :=
  (ContinuousLinearMap.fst ℝ ℝ (𝔼 j)).smulRight R + L.comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 j))

/-- The rays of the cone are the geodesics from `z`. -/
theorem coneMap_eq_geodesic {j : ℕ} (z : M) (V : M → 𝔼 n) (φ : (𝔼 j) → M) (s : ℝ) (w : 𝔼 j) :
    coneMap z V φ (s, w) = geodesic z (V (φ w)) s :=
  expMap_smul (mem_geodesicDomain_of_complete z (V (φ w)) s)

/-- Where `V` inverts `exp_z`, `Ψ(1, w) = φ(w)`. -/
theorem coneMap_one_of {j : ℕ} {z : M} {V : M → 𝔼 n} {φ : (𝔼 j) → M} {w : 𝔼 j}
    (h : expMap (E := 𝔼 n) z (V (φ w)) = φ w) : coneMap z V φ (1, w) = φ w := by
  unfold coneMap
  simpa using h

/-- `Ψ` is `C^∞` at `(s, w₀)` as soon as `V ∘ φ` is `C^∞` at `w₀`. -/
theorem contMDiffAt_coneMap {j : ℕ} {z : M} {V : M → 𝔼 n} {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    (hf : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w₀) (s : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (coneMap z V φ) (s, w₀) := by
  have hf' : ContDiffAt ℝ ∞ (fun w ↦ V (φ w)) w₀ := contMDiffAt_iff_contDiffAt.1 hf
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × 𝔼 j ↦ V (φ p.2)) (s, w₀) :=
    ContDiffAt.comp (g := fun w : 𝔼 j ↦ V (φ w)) (f := Prod.snd) (s, w₀) hf' contDiffAt_snd
  have hg : ContDiffAt ℝ ∞ (fun p : ℝ × 𝔼 j ↦ (p.1 • V (φ p.2) : 𝔼 n)) (s, w₀) :=
    contDiffAt_fst.smul hs
  have hexp := contMDiffAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) z (s • V (φ w₀)))
  exact ContMDiffAt.comp (s, w₀) hexp (contMDiffAt_iff_contDiffAt.2 hg)

/-- The differential of `Ψ` at `(s, w₀)`, from a derivative `A` of `V ∘ φ` at `w₀`. -/
theorem hasMFDerivAt_coneMap {j : ℕ} {z : M} {V : M → 𝔼 n} {φ : (𝔼 j) → M} {w₀ : 𝔼 j}
    {A : (𝔼 j) →L[ℝ] (𝔼 n)} (hA : HasFDerivAt (fun w ↦ V (φ w)) A w₀) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) (coneMap z V φ) (s, w₀)
      ((dExp z (s • V (φ w₀) : 𝔼 n)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (𝔼 j)).smulRight (V (φ w₀)) +
          s • A.comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 j)))) := by
  have h1 : HasFDerivAt (fun p : ℝ × 𝔼 j ↦ V (φ p.2)) (A.comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 j)))
      (s, w₀) :=
    HasFDerivAt.comp (g := fun w : 𝔼 j ↦ V (φ w)) (f := Prod.snd) (s, w₀) hA
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := 𝔼 j))
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := 𝔼 j) (p := (s, w₀))).smul h1
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) (fun p : ℝ × 𝔼 j ↦ (p.1 • V (φ p.2) : 𝔼 n))
      (s, w₀) _ := hasMFDerivAt_iff_hasFDerivAt.2 h2
  have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
    (mem_expDomain_of_completeSpace (E := 𝔼 n) z (s • V (φ w₀)))
  have h4 := HasMFDerivAt.comp (s, w₀) hexp h3
  refine h4.congr_mfderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  simp [add_comm]

/-- **The cone engine at a nondegenerate point**. Let `φ` be `C^∞` at `w₀` with
`φ(w₀) = exp_z(v)` and `D exp_z(v)` injective. Then there is a local inverse `V` of `exp_z` with
`V(φ(w₀)) = v` such that `Ψ = coneMap z V φ` satisfies `Ψ(1, ·) = φ` near `w₀`, is `C^∞` at
`(1, w₀)`, and has differential `D Ψ(1, w₀)(μ, ξ) = μ · D exp_z(v)[v] + Dφ(w₀) ξ`. -/
theorem exists_coneMap {j : ℕ} {z : M} {v : 𝔼 n} (hv : Injective (dExp z v)) {φ : (𝔼 j) → M}
    {w₀ : 𝔼 j} (hφ : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ φ w₀)
    (hφv : φ w₀ = expMap (E := 𝔼 n) z v) :
    ∃ V : M → 𝔼 n, V (φ w₀) = v ∧ (∀ᶠ w in 𝓝 w₀, coneMap z V φ (1, w) = φ w) ∧
      ContMDiffAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (coneMap z V φ) (1, w₀) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼 j) 𝓘(ℝ, 𝔼 n) (coneMap z V φ) (1, w₀)
        (coneDeriv (dExp z v v) (mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀)) := by
  obtain ⟨V, hVs, hVv, hVr, -⟩ := exists_expMap_localInverse (E := 𝔼 n) hv
  rw [← hφv] at hVs hVv hVr
  have heq : ∀ᶠ w in 𝓝 w₀, expMap (E := 𝔼 n) z (V (φ w)) = φ w :=
    hφ.continuousAt.eventually hVr
  have hf : ContMDiffAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) ∞ (fun w ↦ V (φ w)) w₀ :=
    ContMDiffAt.comp w₀ hVs hφ
  refine ⟨V, hVv, ?_, contMDiffAt_coneMap hf 1, ?_⟩
  · filter_upwards [heq] with w hw using coneMap_one_of hw
  · have hA : HasFDerivAt (fun w ↦ V (φ w)) (fderiv ℝ (fun w ↦ V (φ w)) w₀) w₀ :=
      ((contMDiffAt_iff_contDiffAt.1 hf).differentiableAt (by simp)).hasFDerivAt
    set A := fderiv ℝ (fun w ↦ V (φ w)) w₀ with hAdef
    have hgen := hasMFDerivAt_coneMap (z := z) (V := V) (φ := φ) hA 1
    have hexp := hasMFDerivAt_expMap_fiber (E := 𝔼 n)
      (mem_expDomain_of_completeSpace (E := 𝔼 n) z (V (φ w₀)))
    have hAm : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) (fun w ↦ V (φ w)) w₀ A :=
      hasMFDerivAt_iff_hasFDerivAt.2 hA
    have hcomp := HasMFDerivAt.comp w₀ hexp hAm
    have hcomp' : HasMFDerivAt 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ ((dExp z (V (φ w₀))).comp A) :=
      hcomp.congr_of_eventuallyEq (heq.mono fun w hw ↦ hw.symm)
    have hL : (dExp z v).comp A = mfderiv 𝓘(ℝ, 𝔼 j) 𝓘(ℝ, 𝔼 n) φ w₀ := by
      rw [← hVv]; exact hcomp'.mfderiv.symm
    rw [hVv] at hgen
    refine hgen.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun p : ℝ × 𝔼 j ↦ ?_
    rw [← hL]
    simp only [one_smul]
    change dExp z ((1 : ℝ) • v : 𝔼 n) (p.1 • v + A p.2) = p.1 • dExp z v v + dExp z v (A p.2)
    rw [one_smul]
    erw [(dExp z v).map_add, (dExp z v).map_smul]

/-- `D Ψ(1, w₀)` is injective iff `Dφ(w₀)` is injective and the radial velocity is not tangent. -/
theorem injective_coneDeriv_iff {j : ℕ} {R : 𝔼 n} {L : (𝔼 j) →L[ℝ] (𝔼 n)} (hL : Injective L) :
    Injective (coneDeriv R L) ↔ R ∉ Set.range L := by
  constructor
  · intro h ⟨ξ, hξ⟩
    have h0 : coneDeriv R L (-1, ξ) = coneDeriv R L (0, 0) := by
      simp [coneDeriv, hξ]
    have := h h0
    simp at this
  · intro h p q hpq
    simp only [coneDeriv, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      at hpq
    have hμ : p.1 = q.1 := by
      by_contra hne
      apply h
      have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.2 hne
      have e : (p.1 - q.1) • R = L (q.2 - p.2) := by
        rw [map_sub, sub_smul]
        rw [sub_eq_sub_iff_add_eq_add, add_comm (L q.2)]
        exact hpq
      refine ⟨(p.1 - q.1)⁻¹ • (q.2 - p.2), ?_⟩
      rw [map_smul, ← e, smul_smul, inv_mul_cancel₀ hsub, one_smul]
    rw [hμ] at hpq
    have : L p.2 = L q.2 := add_left_cancel hpq
    exact Prod.ext hμ (hL this)

end RicciGeometry
