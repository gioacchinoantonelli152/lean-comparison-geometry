module

public import RicciGeometry.Splitting.CGTheorem1215
public import RicciGeometry.Splitting.CGLevelChart
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Corollary 12.16 (lecture notes p. 68)

If the Riemannian universal cover `M'` of a compact connected `M` with `Ric ≥ 0` is contractible, then
`M' ≅ ℝⁿ` isometrically and `M` is flat.  Proof: by Theorem 12.15 `M' ≃ᵢ N × ℝ^d`,
`N = {u = 0}` compact and a retract of `M'`, hence contractible; for `d < n`, `N` is a compact
Hausdorff topological `(n - d)`-manifold (charts of `CGLevel`) and the input
`ClosedManifoldNotContractibleInput` is contradicted.  So `d = n`, `N` is discrete (charts into
`𝔼 0`) and connected, hence a point.  Flatness: `R(a, b) ∇u_i = 0` for an orthonormal frame, then
curvature naturality along `pr`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u v

/-- A retract of a contractible space is contractible. -/
theorem contractibleSpace_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] {i : Y → X} {r : X → Y} (hi : Continuous i) (hr : Continuous r)
    (h : ∀ y, r (i y) = y) : ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨p, hp⟩ := id_nullhomotopic X
  refine ⟨r p, ?_⟩
  have hp' : ((⟨r, hr⟩ : C(X, Y)).comp (ContinuousMap.id X)).Homotopic
      ((⟨r, hr⟩ : C(X, Y)).comp (ContinuousMap.const X p)) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) hp
  have H := ContinuousMap.Homotopic.comp hp' (ContinuousMap.Homotopic.refl (⟨i, hi⟩ : C(Y, X)))
  have e1 : ((⟨r, hr⟩ : C(X, Y)).comp (ContinuousMap.id X)).comp ⟨i, hi⟩ = ContinuousMap.id Y :=
    ContinuousMap.ext h
  have e2 : ((⟨r, hr⟩ : C(X, Y)).comp (ContinuousMap.const X p)).comp ⟨i, hi⟩ =
      ContinuousMap.const Y (r p) := ContinuousMap.ext fun _ ↦ rfl
  rwa [e1, e2] at H

/-- **Theorem-shaped topological input**: a compact Hausdorff topological `k`-manifold, `k > 0`, is
not contractible (`H_k(X; ℤ/2) ≠ 0`). -/
def ClosedManifoldNotContractibleInput : Prop :=
  ∀ (k : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [ChartedSpace (𝔼 k) X] [CompactSpace X],
    0 < k → ¬ ContractibleSpace X

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]

/-- **Corollary 12.16** (conditional on `ClosedManifoldNotContractibleInput`). -/
theorem corollary_12_16 (hT : ClosedManifoldNotContractibleInput.{v}) [CompactSpace M]
    [ConnectedSpace M] (hRic : RicciGE n M 0)
    {M' : Type v} [EMetricSpace M'] [ChartedSpace (𝔼 n) M'] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M' ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
    [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M'] [ContractibleSpace M']
    {pr : M' → M} (hpr : IsRiemannianCover (n := n) pr) :
    (∃ u : Fin n → M' → ℝ, (∀ i, CMDiff ∞ (u i)) ∧
      (∀ i j x, ⟪rgrad (E := 𝔼 n) (u i) x, rgrad (E := 𝔼 n) (u j) x⟫ = if i = j then 1 else 0) ∧
      ∃ e : M' ≃ᵢ 𝔼 n, ∀ x, e x = WithLp.toLp 2 (fun i ↦ u i x)) ∧
    ∀ (x : M) (a b c : TangentSpace 𝓘(ℝ, 𝔼 n) x), riemannCurvature x a b c = 0 := by
  have : SimplyConnectedSpace M' := inferInstance
  have : ConnectedSpace M' := connectedSpace_of_simplyConnectedSpace M'
  have : CompleteSpace M' := hpr.completeSpace
  have : Nonempty M' := nonempty_of_simplyConnectedSpace M'
  have hRic' : RicciGE n M' 0 :=
    LocalIsometry.ricciGE_of_inner_mfderiv hpr.inner_mfderiv hpr.isLocalDiffeomorph.contMDiff hRic
  obtain ⟨d, hd, u, hu, -, -, hcur, hcpt, e, he⟩ := cgCover_splitting_data hRic hpr
  -- the retraction of `M'` onto the level set
  have hmem : ∀ (s : {x : M' | ∀ i, u i x = 0}),
      ∀ i, u i (e.symm (WithLp.toLp 2 (s, (0 : 𝔼 d)))) = 0 := fun s i ↦ by
    have h1 := he (e.symm (WithLp.toLp 2 (s, (0 : 𝔼 d))))
    rw [e.apply_symm_apply] at h1
    have h2 := congrArg (fun w : 𝔼 d ↦ w i) h1
    simpa using h2.symm
  let r : M' → {x : M' | ∀ i, u i x = 0} := fun x ↦
    ⟨e.symm (WithLp.toLp 2 ((e x).fst, (0 : 𝔼 d))), hmem _⟩
  have hr : Continuous r := by
    have hf : Continuous (@WithLp.fst 2 {x : M' | ∀ i, u i x = 0} (𝔼 d)) :=
      WithLp.continuous_fst 2 _ _
    have h1 : Continuous fun x : M' ↦ (e x).fst := hf.comp e.continuous
    have h2 : Continuous fun x : M' ↦ ((e x).fst, (0 : 𝔼 d)) := h1.prodMk continuous_const
    exact Continuous.subtype_mk (e.symm.continuous.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp h2)) _
  have hrr : ∀ x : {x : M' | ∀ i, u i x = 0}, r x.1 = x := fun x ↦ by
    apply Subtype.ext
    show e.symm (WithLp.toLp 2 ((e x.1).fst, (0 : 𝔼 d))) = x.1
    rw [e.symm_apply_eq]
    have h1 := he x.1
    have h0 : (e x.1).snd = 0 := by
      rw [h1]; ext i; simpa using x.2 i
    apply (WithLp.ofLp_injective 2)
    exact Prod.ext rfl (by simpa using h0.symm)
  -- the level set is a retract of `M'`
  let _ : ChartedSpace (𝔼 (n - d)) (CGLevel u) := cgLevelChartedSpace hRic' hu
  have hdn : d = n := by
    rcases hd.lt_or_eq with hlt | h
    · exfalso
      have : CompactSpace (CGLevel u) := isCompact_iff_compactSpace.mp hcpt
      have : ContractibleSpace (CGLevel u) :=
        contractibleSpace_of_retract (i := Subtype.val) (r := r) continuous_subtype_val hr hrr
      exact hT (n - d) (CGLevel u) (by omega) inferInstance
    · exact h
  subst hdn
  -- `N` is discrete and connected, hence a point
  have : IsEmpty (Fin (d - d)) := by rw [Nat.sub_self]; infer_instance
  have : Subsingleton (𝔼 (d - d)) := ⟨fun a b ↦ by ext i; exact isEmptyElim i⟩
  have : DiscreteTopology (CGLevel u) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro y
    have : ({y} : Set (CGLevel u)) = (chartAt (𝔼 (d - d)) y).source := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rw [mem_singleton_iff.mp hz]; exact mem_chart_source _ _
      · exact mem_singleton_iff.mpr ((chartAt (𝔼 (d - d)) y).injOn hz (mem_chart_source _ _)
          (Subsingleton.elim _ _))
    rw [this]; exact (chartAt (𝔼 (d - d)) y).open_source
  have : ConnectedSpace (CGLevel u) :=
    Function.Surjective.connectedSpace (f := r) (fun x ↦ ⟨x.1, hrr x⟩) hr
  have : Subsingleton (CGLevel u) := ⟨fun x y ↦ by
    have h := (isClopen_discrete ({y} : Set (CGLevel u))).eq_univ (singleton_nonempty y)
    have hx : x ∈ ({y} : Set (CGLevel u)) := h ▸ mem_univ x
    exact hx⟩
  have hsub : Subsingleton {x : M' | ∀ i, u i x = 0} := inferInstanceAs (Subsingleton (CGLevel u))
  -- the isometry `M' ≃ᵢ 𝔼 n`
  let Φ : WithLp 2 ({x : M' | ∀ i, u i x = 0} × 𝔼 d) ≃ᵢ 𝔼 d :=
    { toFun := fun p ↦ p.snd
      invFun := fun v ↦ WithLp.toLp 2 (r (Classical.arbitrary M'), v)
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun v ↦ rfl
      isometry_toFun := fun (p q : WithLp 2 ({x : M' | ∀ i, u i x = 0} × 𝔼 d)) ↦ by
        show edist p.snd q.snd = edist p q
        have h := WithLp.prod_edist_eq_add (p := 2) (by norm_num) p q
        rw [edist_eq_zero.mpr (Subsingleton.elim p.fst q.fst)] at h
        rw [h]
        norm_num
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num }
  refine ⟨⟨u, hu.1, hu.2.2, e.trans Φ, fun x ↦ he x⟩, ?_⟩
  -- flatness
  have key : ∀ (y : M') (a b c : TangentSpace 𝓘(ℝ, 𝔼 d) y), riemannCurvature y a b c = 0 := by
    intro y a b c
    have hv : Orthonormal ℝ (fun i : Fin d ↦ rgrad (E := 𝔼 d) (u i) y) := by
      rw [orthonormal_iff_ite]; exact fun i j ↦ hu.2.2 i j y
    have hcard : Module.finrank ℝ (TangentSpace 𝓘(ℝ, 𝔼 d) y) = Fintype.card (Fin d) := by
      rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin
    obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (s := Set.univ)
      hcard (v := fun i : Fin d ↦ rgrad (E := 𝔼 d) (u i) y) (hv.comp _ Subtype.val_injective)
    have hc := B.sum_repr c
    have hmap := map_sum ((curvTensor (E := 𝔼 d) y).toFun a b) (fun i ↦ B.repr c i • B i)
      Finset.univ
    have h0 : ∀ i, riemannCurvature y a b (B i) = 0 := fun i ↦ by
      rw [hB i (Set.mem_univ i)]; exact hcur i y a b
    rw [hc] at hmap
    simp only [map_smul] at hmap
    have : riemannCurvature y a b c = ∑ i, B.repr c i • riemannCurvature y a b (B i) := hmap
    rw [this]
    simp [h0]
  intro x a0 b0 c0
  obtain ⟨y, rfl⟩ := hpr.surjective x
  obtain ⟨Lv, hLv⟩ := LocalIsometry.mfderiv_isInvertible_of_inner hpr.inner_mfderiv y
  have hsurj : ∀ w : TangentSpace 𝓘(ℝ, 𝔼 d) (pr y), ∃ v : TangentSpace 𝓘(ℝ, 𝔼 d) y,
      mfderiv 𝓘(ℝ, 𝔼 d) 𝓘(ℝ, 𝔼 d) pr y v = w := fun w ↦
    ⟨Lv.symm w, by rw [← hLv]; exact Lv.apply_symm_apply w⟩
  obtain ⟨a, rfl⟩ := hsurj a0
  obtain ⟨b, rfl⟩ := hsurj b0
  obtain ⟨c, rfl⟩ := hsurj c0
  rw [← LocalIsometry.mfderiv_riemannCurvature_of_inner_mfderiv hpr.inner_mfderiv
    hpr.isLocalDiffeomorph.contMDiff y a b c, key y a b c, map_zero]

end RicciGeometry
