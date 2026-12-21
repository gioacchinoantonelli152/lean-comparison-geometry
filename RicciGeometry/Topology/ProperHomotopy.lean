module

public import RicciGeometry.Topology.CylinderSmoothing
public import RicciGeometry.Topology.DegreeCovering
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Theorem A: a proper homotopy starting at the identity ends at a surjective map (CM-3)

On a smooth Hausdorff σ-compact manifold `M`, let `G : I × M → M` be a proper homotopy with
`G₀ = id`.  Then `G₁` is surjective.  The proof clamps the time, smooths the clamped homotopy in
one chart on the cylinder `Cyl M` (`exists_cyl_smoothing`) and applies the proved covering lemma
`coveringLemmaInput` to the cylinder, modelled on `𝔼 (1 + n)`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

universe u

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- A point outside a closed set has a closed chart ball (in the chart at the point) whose
preimage under the chart inverse misses the set. -/
theorem exists_chartBall_disjoint {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] (q : M) (S : Set M) (hS : IsClosed S) (hq : q ∉ S) :
    ∃ R : ℝ, 0 < R ∧
      Metric.closedBall (chartAt (𝔼 n) q q) R ⊆ (chartAt (𝔼 n) q).target ∧
      ∀ w ∈ Metric.closedBall (chartAt (𝔼 n) q q) R, (chartAt (𝔼 n) q).symm w ∉ S := by
  set φ := chartAt (𝔼 n) q with hφ
  have hW : IsOpen (φ.target ∩ φ.symm ⁻¹' Sᶜ) := φ.isOpen_inter_preimage_symm hS.isOpen_compl
  have hmem : φ q ∈ φ.target ∩ φ.symm ⁻¹' Sᶜ :=
    ⟨φ.map_source (mem_chart_source _ _), by simpa [φ.left_inv (mem_chart_source _ _)] using hq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hmem
  refine ⟨ε / 2, by positivity, ?_, ?_⟩
  · intro w hw
    exact (hball (Metric.closedBall_subset_ball (by linarith) hw)).1
  · intro w hw
    exact (hball (Metric.closedBall_subset_ball (by linarith) hw)).2

/-- `‖cylLinear⁻¹ (t, 0)‖ = |t|`. -/
theorem cylLinear_symm_norm_zero (n : ℕ) (t : ℝ) : ‖(cylLinear n).symm (t, (0 : 𝔼 n))‖ = |t| := by
  have h := cylLinear_symm_norm_sq n t 0
  rw [norm_zero] at h
  have h2 : ‖(cylLinear n).symm (t, (0 : 𝔼 n))‖ ^ 2 = |t| ^ 2 := by rw [h, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h2

/-- **Proper homotopy theorem.** On a smooth Hausdorff σ-compact manifold, a proper homotopy
starting at the identity ends at a surjective map. -/
theorem surjective_of_properHomotopy_id {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [SigmaCompactSpace M] [ChartedSpace (𝔼 n) M] [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
    (G : C(unitInterval × M, M)) (h0 : ∀ m, G (0, m) = m)
    (hG : ∀ K : Set M, IsCompact K → IsCompact (G ⁻¹' K)) :
    Function.Surjective fun m ↦ G (1, m) := by
  classical
  intro q
  by_contra hq
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (𝔼 n) M
  have hprop : IsProperMap G :=
    isProperMap_iff_isCompact_preimage.2 ⟨G.continuous, fun K hK ↦ hG K hK⟩
  -- the range of `G₁` is closed
  obtain ⟨S, hSdef⟩ : ∃ S : Set M, S = G '' (({1} : Set unitInterval) ×ˢ univ) := ⟨_, rfl⟩
  have hS : IsClosed S := hSdef ▸ hprop.isClosedMap _ (isClosed_singleton.prod isClosed_univ)
  have hmemS : ∀ m, G (1, m) ∈ S := fun m ↦ hSdef ▸ ⟨(1, m), by simp, rfl⟩
  have hqS : q ∉ S := by
    rw [hSdef]
    rintro ⟨⟨s, m⟩, ⟨hs, -⟩, h⟩
    have hs' : s = 1 := hs
    subst hs'
    exact hq ⟨m, h⟩
  -- the chart ball
  set φ := chartAt (𝔼 n) q with hφ
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : 𝔼 n, y₀ = φ q := ⟨_, rfl⟩
  obtain ⟨R, hR, hRt, hRS⟩ := exists_chartBall_disjoint (n := n) q S hS hqS
  rw [← hy₀] at hRt hRS
  obtain ⟨K, hKdef⟩ : ∃ K : Set M, K = φ.symm '' Metric.closedBall y₀ R := ⟨_, rfl⟩
  have hKc : IsCompact K := hKdef ▸
    (isCompact_closedBall y₀ R).image_of_continuousOn (φ.continuousOn_symm.mono hRt)
  have hKcl : IsClosed K := hKc.isClosed
  have hKsrc : K ⊆ φ.source := by
    rw [hKdef]; rintro _ ⟨w, hw, rfl⟩; exact φ.map_target (hRt hw)
  have hKS : ∀ m ∈ K, m ∉ S := by
    rw [hKdef]; rintro _ ⟨w, hw, rfl⟩; exact hRS w hw
  have hKφ : ∀ m ∈ K, φ m ∈ Metric.closedBall y₀ R := by
    rw [hKdef]; rintro _ ⟨w, hw, rfl⟩; rw [φ.right_inv (hRt hw)]; exact hw
  have hqK : q ∈ K := hKdef ▸ ⟨y₀, Metric.mem_closedBall_self hR.le, by
    rw [hy₀]; exact φ.left_inv (mem_chart_source _ _)⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Set M, V = φ.source ∩ φ ⁻¹' Metric.ball y₀ R := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ φ.isOpen_inter_preimage Metric.isOpen_ball
  have hVK : ∀ m ∈ V, m ∈ K := by
    intro m hm
    rw [hVdef] at hm
    rw [hKdef]
    exact ⟨φ m, Metric.ball_subset_closedBall hm.2, φ.left_inv hm.1⟩
  -- the clamped homotopy
  obtain ⟨Gt, hGtdef⟩ : ∃ Gt : ℝ × M → M,
      ∀ p, Gt p = G (Set.projIcc (0 : ℝ) 1 zero_le_one p.1, p.2) := ⟨_, fun _ ↦ rfl⟩
  have hGt : Continuous Gt := by
    have : Gt = fun p ↦ G (Set.projIcc (0 : ℝ) 1 zero_le_one p.1, p.2) := funext hGtdef
    rw [this]
    exact G.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hGt0 : ∀ p : ℝ × M, p.1 ≤ 0 → Gt p = p.2 := by
    intro p hp
    have : Set.projIcc (0 : ℝ) 1 zero_le_one p.1 = 0 := by
      rw [Set.projIcc_of_le_left _ hp]; rfl
    rw [hGtdef, this]; exact h0 _
  have hGt1 : ∀ p : ℝ × M, 1 ≤ p.1 → Gt p ∈ S := by
    intro p hp
    have : Set.projIcc (0 : ℝ) 1 zero_le_one p.1 = 1 := by
      rw [Set.projIcc_of_right_le _ hp]; rfl
    rw [hGtdef, this]; exact hmemS _
  -- smoothing
  obtain ⟨g, hgs, hgc, hge⟩ := exists_cyl_smoothing Gt q K (R / 4) hGt hGt0 hKcl hKsrc
    (by positivity)
  rw [← hφ] at hgc hge
  obtain ⟨u, hu⟩ : ∃ u : Cyl M → 𝔼 (1 + n),
      ∀ p, u p = (cylLinear n).symm (p.1, (2 / R) • (g p - y₀)) := ⟨_, fun _ ↦ rfl⟩
  have hus : ContMDiff 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, 𝔼 (1 + n)) ∞ u := by
    have h1 : ContMDiff 𝓘(ℝ, 𝔼 (1 + n)) 𝓘(ℝ, ℝ × 𝔼 n) ∞
        (fun p : Cyl M ↦ (p.1, (2 / R) • (g p - y₀))) :=
      contMDiff_cyl_fst.prodMk_space
        ((contDiff_const_smul (2 / R)).contMDiff.comp (hgs.sub contMDiff_const))
    have h2 : ContMDiff 𝓘(ℝ, ℝ × 𝔼 n) 𝓘(ℝ, 𝔼 (1 + n)) ∞ (cylLinear n).symm :=
      (cylLinear n).symm.contDiff.contMDiff
    have h3 := h2.comp h1
    have : u = (cylLinear n).symm ∘ (fun p : Cyl M ↦ (p.1, (2 / R) • (g p - y₀))) :=
      funext hu
    rw [this]; exact h3
  -- the open set
  obtain ⟨U, hU⟩ : ∃ U : Set (Cyl M), ∀ p, p ∈ U ↔ p.1 ∈ Ioo (-1 : ℝ) 2 ∧ Gt p ∈ V :=
    ⟨{p | p.1 ∈ Ioo (-1 : ℝ) 2 ∧ Gt p ∈ V}, fun _ ↦ Iff.rfl⟩
  have hUo : IsOpen U := by
    have : IsOpen {p : ℝ × M | p.1 ∈ Ioo (-1 : ℝ) 2 ∧ Gt p ∈ V} :=
      (isOpen_Ioo.preimage continuous_fst).inter (hVo.preimage hGt)
    have e : U = {p : Cyl M | p.1 ∈ Ioo (-1 : ℝ) 2 ∧ Gt p ∈ V} := Set.ext hU
    rw [e]; exact this
  obtain ⟨C, hCdef⟩ : ∃ C : Set (Cyl M), ∀ p, p ∈ C ↔ p.1 ∈ Icc (-1 : ℝ) 2 ∧ Gt p ∈ K :=
    ⟨{p | p.1 ∈ Icc (-1 : ℝ) 2 ∧ Gt p ∈ K}, fun _ ↦ Iff.rfl⟩
  have hCcl : IsClosed C := by
    have : IsClosed {p : ℝ × M | p.1 ∈ Icc (-1 : ℝ) 2 ∧ Gt p ∈ K} :=
      (isClosed_Icc.preimage continuous_fst).inter (hKcl.preimage hGt)
    have e : C = {p : Cyl M | p.1 ∈ Icc (-1 : ℝ) 2 ∧ Gt p ∈ K} := Set.ext hCdef
    rw [e]; exact this
  have hCc : IsCompact C := by
    have h1 : IsCompact (Icc (-1 : ℝ) 2 ×ˢ (Prod.snd '' (G ⁻¹' K))) :=
      isCompact_Icc.prod ((hG K hKc).image continuous_snd)
    refine IsCompact.of_isClosed_subset (X := Cyl M) h1 hCcl ?_
    intro p hp
    obtain ⟨h1, h2⟩ := (hCdef p).1 hp
    have h2' : G (Set.projIcc (0 : ℝ) 1 zero_le_one p.1, p.2) ∈ K := by
      rw [← hGtdef p]; exact h2
    exact ⟨h1, _, h2', rfl⟩
  have hUC : U ⊆ C := by
    intro p hp
    obtain ⟨h1, h2⟩ := (hU p).1 hp
    exact (hCdef p).2 ⟨Ioo_subset_Icc_self h1, hVK _ h2⟩
  have hclC : closure U ⊆ C := closure_minimal hUC hCcl
  have hcl : IsCompact (closure U) := hCc.of_isClosed_subset isClosed_closure hclC
  -- the frontier
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : 𝔼 (1 + n), c₀ = (cylLinear n).symm (1 / 2, 0) := ⟨_, rfl⟩
  have hfr : Disjoint (u '' frontier U) (Metric.ball c₀ (5 / 4)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hb
    rw [hUo.frontier_eq] at hp
    obtain ⟨hpc, hpU⟩ := hp
    obtain ⟨hp1, hp2⟩ := (hCdef p).1 (hclC hpc)
    have hdiff : u p - c₀ = (cylLinear n).symm (p.1 - 1 / 2, (2 / R) • (g p - y₀)) := by
      rw [hu, hc₀, cylLinear_symm_sub, sub_zero]
    rw [Metric.mem_ball, dist_eq_norm, hdiff] at hb
    by_cases ht : p.1 ∈ Ioo (-1 : ℝ) 2
    · have hnV : Gt p ∉ V := fun h ↦ hpU ((hU p).2 ⟨ht, h⟩)
      have hnb : φ (Gt p) ∉ Metric.ball y₀ R := fun h ↦ hnV (hVdef ▸ ⟨hKsrc hp2, h⟩)
      have hR1 : R ≤ dist (φ (Gt p)) y₀ := by
        simpa [Metric.mem_ball, not_lt] using hnb
      have hd : dist (φ (Gt p)) (g p) < R / 4 := by rw [dist_comm]; exact hgc p hp2
      have htri := dist_triangle (φ (Gt p)) (g p) y₀
      have h3 : 3 * R / 4 ≤ ‖g p - y₀‖ := by
        linarith [dist_eq_norm (g p) y₀]
      have h4 : (3 : ℝ) / 2 ≤ ‖(2 / R) • (g p - y₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (3 : ℝ) / 2 = 2 / R * (3 * R / 4) := by field_simp; ring
          _ ≤ _ := by gcongr
      linarith [le_norm_cylLinear_symm_snd n (p.1 - 1 / 2) ((2 / R) • (g p - y₀))]
    · have h5 : (3 : ℝ) / 2 ≤ |p.1 - 1 / 2| := by
        rcases eq_or_lt_of_le hp1.1 with h | h
        · rw [← h]; norm_num [abs_of_neg]
        · rcases eq_or_lt_of_le hp1.2 with h' | h'
          · rw [h']; norm_num [abs_of_pos]
          · exact absurd ⟨h, h'⟩ ht
      linarith [le_norm_cylLinear_symm_fst n (p.1 - 1 / 2) ((2 / R) • (g p - y₀))]
  -- the fibre over `a = L⁻¹ (-1/2, 0)`
  obtain ⟨a, ha⟩ : ∃ a : 𝔼 (1 + n), a = (cylLinear n).symm (-1 / 2, 0) := ⟨_, rfl⟩
  have hinj : ∀ (t t' : ℝ) (b b' : 𝔼 n), (cylLinear n).symm (t, b) = (cylLinear n).symm (t', b') →
      t = t' ∧ b = b' := fun t t' b b' h ↦ by
    simpa using Prod.ext_iff.1 ((cylLinear n).symm.injective h)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Cyl M, p₀ = ((-1 / 2 : ℝ), q) := ⟨_, rfl⟩
  have hp₀1 : p₀.1 = -1 / 2 := by rw [hp₀]
  have hp₀2 : p₀.2 = q := by rw [hp₀]
  have hfib : ∀ x : Cyl M, x ∈ U → u x = a → x = p₀ := by
    intro x hx hxa
    rw [hu, ha] at hxa
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ hxa
    have hgx : g x = y₀ := by
      rcases smul_eq_zero.1 h2 with h | h
      · exact absurd h (by positivity)
      · exact sub_eq_zero.1 h
    obtain ⟨hxt, hxV⟩ := (hU x).1 hx
    have hGx : Gt x = x.2 := hGt0 x (by linarith)
    rw [hGx] at hxV
    have hxV' := hVdef ▸ hxV
    have hg2 := hge x (by linarith) (hVK _ hxV)
    have hq2 : φ x.2 = φ q := by rw [← hg2, hgx, hy₀]
    exact Prod.ext (h1.trans hp₀1.symm)
      ((φ.injOn hxV'.1 (mem_chart_source _ _) hq2).trans hp₀2.symm)
  have hp₀V : p₀.2 ∈ V := by
    rw [hp₀2, hVdef]
    exact ⟨mem_chart_source _ _, by rw [mem_preimage, ← hy₀]; exact Metric.mem_ball_self hR⟩
  have hp₀U : p₀ ∈ U := by
    refine (hU _).2 ⟨⟨by rw [hp₀1]; norm_num, by rw [hp₀1]; norm_num⟩, ?_⟩
    rw [hGt0 p₀ (by rw [hp₀1]; norm_num)]
    exact hp₀V
  have hup₀ : u p₀ = a := by
    rw [hu, ha]
    have h := hge p₀ (by rw [hp₀1]; norm_num) (by rw [hp₀2]; exact hqK)
    have h' : g p₀ - y₀ = 0 := by rw [h, hp₀2, hy₀]; exact sub_self _
    rw [h', smul_zero, hp₀1]
  have hfibU : Nat.card (fiberOn U u a) = 1 := by
    show Nat.card {x : Cyl M // x ∈ U ∧ u x = a} = 1
    have : Unique {x : Cyl M // x ∈ U ∧ u x = a} :=
      { default := ⟨_, hp₀U, hup₀⟩
        uniq := fun x ↦ Subtype.ext (hfib x.1 x.2.1 x.2.2) }
    exact Nat.card_unique
  have hreg : IsRegularValueOn U u a := by
    intro x hx hxa
    rw [hfib x hx hxa]
    have hp₀' : p₀ = ((-1 / 2 : ℝ), q) := hp₀
    rw [hp₀']
    refine cyl_mfderiv_surjective_of_eventuallyEq_affine (-1 / 2) q y₀ (c := 2 / R)
      (by positivity) ?_
    have hWo : IsOpen {p : ℝ × M | p.1 < -1 / 4 ∧ p.2 ∈ V} :=
      (isOpen_Iio.preimage continuous_fst).inter (hVo.preimage continuous_snd)
    have hmemW : (((-1 / 2 : ℝ), q) : Cyl M) ∈ {p : ℝ × M | p.1 < -1 / 4 ∧ p.2 ∈ V} := by
      rw [← hp₀]
      exact ⟨by rw [hp₀1]; norm_num, hp₀V⟩
    refine Filter.eventuallyEq_of_mem (hWo.mem_nhds hmemW) (fun p hp ↦ ?_)
    refine (hu p).trans ?_
    show _ = (cylLinear n).symm (p.1, (2 / R) • (φ p.2 - y₀))
    rw [hge p (le_of_lt hp.1) (hVK _ hp.2)]
  -- the covering lemma
  have hmemB : ∀ t : ℝ, |t - 1 / 2| < 5 / 4 →
      (cylLinear n).symm (t, 0) ∈ Metric.ball c₀ (5 / 4) := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, hc₀, cylLinear_symm_sub, sub_zero,
      cylLinear_symm_norm_zero]
    exact ht
  have hcov := coveringLemmaInput.{u} (1 + n) (Cyl M) U u c₀ a (5 / 4) hUo hcl
    hus.continuous.continuousOn hus.contMDiffOn hfr
    (ha ▸ hmemB (-1 / 2) (by rw [abs_lt]; constructor <;> norm_num))
    hreg (by rw [hfibU]; exact odd_one)
  obtain ⟨x, hxU, hxb⟩ := hcov (hmemB (3 / 2) (by rw [abs_lt]; constructor <;> norm_num))
  rw [hu] at hxb
  obtain ⟨h1, -⟩ := hinj _ _ _ _ hxb
  obtain ⟨-, hxV⟩ := (hU x).1 hxU
  exact hKS _ (hVK _ hxV) (hGt1 x (by rw [h1]; norm_num))

end RicciGeometry
