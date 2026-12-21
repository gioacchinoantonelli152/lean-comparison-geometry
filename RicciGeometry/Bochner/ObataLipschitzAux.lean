module

public import RicciGeometry.Comparison.ModelBall
public import RicciGeometry.Manifold.HopfRinowNotes
public import RicciGeometry.Analysis.SphereCurve
public import RicciGeometry.Analysis.SpherePolarInv
public import IntermediateCurvature.Analysis.LipCalculus

/-!
# Obata rigidity, Step 3b: the map `F = Ψ ∘ V` (set-up)

* `ObataFData k p q L V`: the data produced by the earlier steps: a model ball of radius
  `π/√k` at `p` in orthonormal coordinates `L`, a smooth inverse `V` of `exp_p ∘ L` on the open
  ball `B = B_{π/√k}(p)`, every point outside `B` equals `q`, and `d(p,·) + d(q,·) = π/√k`.
* `obataF`: `F x = Ψ (V x)` for `x ≠ q` and `F q = S` (the south pole).
* `obataF_norm`, `obataF_continuous`, `obataF_injective`.
* `le_of_finite_cuts`: a pseudo-metric bound on an interval from a bound on the open pieces
  between finitely many cut points.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Real

universe u

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-! ### A pure real lemma: splitting at finitely many cut points -/

/-- If `ρ` satisfies the triangle inequality, `ρ a a ≤ 0`, and `ρ a b ≤ b - a` whenever `(a, b)`
contains no point of the finite set `T`, then `ρ a b ≤ b - a` for all `u ≤ a ≤ b ≤ w`. -/
theorem le_of_finite_cuts {ρ : ℝ → ℝ → ℝ} (hρ : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    (h0 : ∀ a, ρ a a ≤ 0) {T : Set ℝ} (hT : T.Finite) {u w : ℝ}
    (hpiece : ∀ a b, u ≤ a → a < b → b ≤ w → Ioo a b ∩ T = ∅ → ρ a b ≤ b - a) :
    ∀ a b, u ≤ a → a ≤ b → b ≤ w → ρ a b ≤ b - a := by
  have key : ∀ N : ℕ, ∀ a b, u ≤ a → a < b → b ≤ w → (Ioo a b ∩ T).ncard = N →
      ρ a b ≤ b - a := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b ha hab hb hN
      by_cases he : Ioo a b ∩ T = ∅
      · exact hpiece a b ha hab hb he
      · obtain ⟨c, hcI, hcT⟩ := Set.nonempty_iff_ne_empty.2 he
        have hfin : (Ioo a b ∩ T).Finite := hT.subset inter_subset_right
        have h1 : (Ioo a c ∩ T).ncard < N := by
          rw [← hN]
          refine Set.ncard_lt_ncard ⟨inter_subset_inter_left _ (Ioo_subset_Ioo_right hcI.2.le), ?_⟩ hfin
          intro hsub
          exact (hsub ⟨hcI, hcT⟩).1.2.false
        have h2 : (Ioo c b ∩ T).ncard < N := by
          rw [← hN]
          refine Set.ncard_lt_ncard ⟨inter_subset_inter_left _ (Ioo_subset_Ioo_left hcI.1.le), ?_⟩ hfin
          intro hsub
          exact (hsub ⟨hcI, hcT⟩).1.1.false
        have e1 := ih _ h1 a c ha hcI.1 (hcI.2.le.trans hb) rfl
        have e2 := ih _ h2 c b (ha.trans hcI.1.le) hcI.2 hb rfl
        linarith [hρ a c b]
  intro a b ha hab hb
  rcases hab.eq_or_lt with rfl | hlt
  · simpa using h0 a
  · exact key _ a b ha hlt hb rfl

/-! ### The chord is at most `R` times the angle -/

theorem norm_sub_le_mul_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} {R : ℝ} (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    ‖x - y‖ ≤ R * InnerProductGeometry.angle x y := by
  have hR : 0 ≤ R := hx ▸ norm_nonneg x
  rw [norm_sub_eq_two_mul_sin_half_angle hx hy]
  have := Real.sin_le (x := InnerProductGeometry.angle x y / 2)
    (by linarith [InnerProductGeometry.angle_nonneg x y])
  nlinarith

/-! ### The map `F` -/

section Setup

variable {m : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M]
  [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]

/-- The south pole `S = -e₀/√k` of the round sphere of radius `1/√k` in `𝔼 (m + 2)`. -/
def sphereSouth (m : ℕ) (k : ℝ) : 𝔼 (m + 1 + 1) := -((1 / √k) • sphereE0 (m + 1))

/-- **The data of Step 3b.** A model ball of radius `π/√k` at `p` in orthonormal coordinates `L`
(O-4), a smooth inverse `V` of `exp_p ∘ L` on the open ball `B = B_{π/√k}(p)`, every point outside
`B` equal to `q`, and `d(p, ·) + d(q, ·) = π/√k` (O-3). -/
structure ObataFData (k : ℝ) (p q : M) (L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1)))
    (V : M → 𝔼 (m + 1)) : Prop where
  pos : 0 < k
  orth : IsOrthonormalCoord p L
  model : IsModelBall k (π / √k) p L
  smooth : ContMDiffOn 𝓘(ℝ, 𝔼 (m + 1)) 𝓘(ℝ, 𝔼 (m + 1)) ∞ V
    (eball p (ENNReal.ofReal (π / √k)))
  inv : ∀ x ∈ eball p (ENNReal.ofReal (π / √k)),
    V x ∈ ball (0 : 𝔼 (m + 1)) (π / √k) ∧ expMap (E := 𝔼 (m + 1)) p (L (V x)) = x
  far : ∀ x, ENNReal.ofReal (π / √k) ≤ edist p x → x = q
  dsum : ∀ x, distFn p x + distFn q x = π / √k

/-- `F x = Ψ (V x)` for `x ≠ q`, `F q = S`. -/
def obataF (k : ℝ) (q : M) (V : M → 𝔼 (m + 1)) (x : M) : 𝔼 (m + 1 + 1) := by
  classical
  exact if x = q then sphereSouth m k else polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) (V x)

omit [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M] [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] in
theorem obataF_of_ne {k : ℝ} {q x : M} {V : M → 𝔼 (m + 1)} (h : x ≠ q) :
    obataF k q V x = polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) (V x) := by
  simp [obataF, h]

omit [EMetricSpace M] [ChartedSpace (𝔼 (m + 1)) M] [IsManifold 𝓘(ℝ, 𝔼 (m + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] in
theorem obataF_q (k : ℝ) (q : M) (V : M → 𝔼 (m + 1)) : obataF k q V q = sphereSouth m k := by
  simp [obataF]

theorem norm_sphereSouth {k : ℝ} (hk : 0 < k) : ‖sphereSouth m k‖ = 1 / √k := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  rw [sphereSouth, norm_neg, norm_smul, norm_sphereE0, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  ring

variable [CompleteSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M]
  {k : ℝ} {p q : M} {L : (𝔼 (m + 1)) ≃L[ℝ] (𝔼 (m + 1))} {V : M → 𝔼 (m + 1)}

theorem ObataFData.edist_eq (_h : ObataFData k p q L V) (x y : M) : edist x y = ENNReal.ofReal (distFn x y) := by
  obtain ⟨v, -, hd, -⟩ := exists_expMap_eq_edist_of_completeSpace (E := 𝔼 (m + 1)) x y
  rw [distFn, hd, ENNReal.toReal_ofReal (tnorm_nonneg x v)]

theorem ObataFData.q_notMem (h : ObataFData k p q L V) :
    q ∉ eball p (ENNReal.ofReal (π / √k)) := by
  have hq := h.dsum q
  rw [distFn_self] at hq
  have hq' : distFn p q = π / √k := by linarith
  rw [mem_eball, edist_comm, h.edist_eq, hq']
  exact lt_irrefl _

theorem ObataFData.mem_eball_iff (h : ObataFData k p q L V) {x : M} :
    x ∈ eball p (ENNReal.ofReal (π / √k)) ↔ x ≠ q := by
  constructor
  · rintro hx rfl; exact h.q_notMem hx
  · intro hx
    by_contra hn
    exact hx (h.far x (by rw [mem_eball, not_lt, edist_comm] at hn; exact hn))

/-- On `B`, `‖V x‖ = d(p, x)` (the normal coordinate is the distance). -/
theorem ObataFData.norm_V (h : ObataFData k p q L V) {x : M} (hx : x ≠ q) :
    ‖V x‖ = distFn p x := by
  obtain ⟨hv, hvx⟩ := h.inv x (h.mem_eball_iff.2 hx)
  have hd : edist p (expMap (E := 𝔼 (m + 1)) p (L (V x))) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) p) _ (L (V x))) :=
    segInt_subset_segDom (map_mem_segInt h.model.cutTime_ge hv)
  rw [hvx, h.orth.tnorm] at hd
  rw [distFn, hd, ENNReal.toReal_ofReal (norm_nonneg _)]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 (m + 1)) ∞ (𝔼 (m + 1))
    (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 (m + 1)) x)] [CompleteSpace M] [ConnectedSpace M]
  [IsRiemannianManifold 𝓘(ℝ, 𝔼 (m + 1)) M] in
theorem ObataFData.norm_F (h : ObataFData k p q L V) (x : M) : ‖obataF k q V x‖ = 1 / √k := by
  by_cases hx : x = q
  · rw [hx, obataF_q]; exact norm_sphereSouth h.pos
  · rw [obataF_of_ne hx]
    exact norm_polarSphere h.pos (norm_sphereE0 _) (inner_sphereE0_sphereIota _) _

/-- `∠(S, F x) = √k d(q, x)`. -/
theorem ObataFData.angle_south_F (h : ObataFData k p q L V) (x : M) :
    InnerProductGeometry.angle (sphereSouth m k) (obataF k q V x) = √k * distFn q x := by
  have hs : 0 < √k := Real.sqrt_pos.2 h.pos
  by_cases hx : x = q
  · subst hx
    rw [obataF_q, distFn_self, mul_zero, InnerProductGeometry.angle_self]
    intro h0
    have := norm_sphereSouth (m := m) h.pos
    rw [h0, norm_zero] at this
    exact (one_div_pos.2 hs).ne this
  · rw [obataF_of_ne hx]
    have hv : ‖V x‖ ≤ π / √k := (mem_ball_zero_iff.1 (h.inv x (h.mem_eball_iff.2 hx)).1).le
    have := angle_south_polarSphere h.pos (norm_sphereE0 (m + 1))
      (inner_sphereE0_sphereIota (m + 1)) hv
    rw [sphereSouth, this, h.norm_V hx]
    have h2 := h.dsum x
    have h3 : distFn q x = π / √k - distFn p x := by linarith
    rw [h3]
    field_simp

/-- `‖F x - F q‖ ≤ d(q, x)`. -/
theorem ObataFData.norm_sub_F_le (h : ObataFData k p q L V) (x : M) :
    ‖obataF k q V x - obataF k q V q‖ ≤ distFn q x := by
  have hs : 0 < √k := Real.sqrt_pos.2 h.pos
  have h1 := norm_sub_le_mul_angle (h.norm_F x) (h.norm_F q)
  rw [obataF_q (m := m)] at h1 ⊢
  rw [InnerProductGeometry.angle_comm, h.angle_south_F] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

theorem ObataFData.continuous (h : ObataFData k p q L V) : Continuous (obataF k q V) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = q
  · subst hx
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h.norm_sub_F_le ?_
    have hc : Continuous (distFn x) := (lipschitzWith_distFn x).continuous
    simpa [distFn_self] using hc.tendsto x
  · have hB : eball p (ENNReal.ofReal (π / √k)) ∈ 𝓝 x :=
      Metric.isOpen_eball.mem_nhds (h.mem_eball_iff.2 hx)
    have hV : ContinuousAt V x := h.smooth.continuousOn.continuousAt hB
    have : ContinuousAt (fun y ↦ polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) (V y)) x :=
      (continuous_polarSphere h.pos).continuousAt.comp hV
    refine this.congr ?_
    filter_upwards [hB] with y hy
    exact (obataF_of_ne (h.mem_eball_iff.1 hy)).symm

theorem ObataFData.injective (h : ObataFData k p q L V) : Injective (obataF k q V) := by
  have himg : polarSphere k (sphereE0 (m + 1)) (sphereIota (m + 1)) '' ball (0 : 𝔼 (m + 1)) (π / √k) =
      sphere (0 : 𝔼 (m + 1 + 1)) (1 / √k) \ {sphereSouth m k} :=
    image_polarSphere_ball (n := m + 1) h.pos
  have hmem : ∀ x, x ≠ q → obataF k q V x ∈
      sphere (0 : 𝔼 (m + 1 + 1)) (1 / √k) \ {sphereSouth m k} := by
    intro x hx
    rw [obataF_of_ne hx, ← himg]
    exact ⟨V x, (h.inv x (h.mem_eball_iff.2 hx)).1, rfl⟩
  have hex : ∀ x y, x ≠ q → y ≠ q → obataF k q V x = obataF k q V y → x = y := by
    intro x y hx hy hxy
    rw [obataF_of_ne hx, obataF_of_ne hy] at hxy
    obtain ⟨hvx, ex⟩ := h.inv x (h.mem_eball_iff.2 hx)
    obtain ⟨hvy, ey⟩ := h.inv y (h.mem_eball_iff.2 hy)
    have := injOn_polarSphere h.pos hvx hvy hxy
    rw [← ex, ← ey, this]
  intro x y hxy
  by_cases hx : x = q <;> by_cases hy : y = q
  · rw [hx, hy]
  · exfalso
    rw [hx, obataF_q] at hxy
    exact (hmem y hy).2 hxy.symm
  · exfalso
    rw [hy, obataF_q] at hxy
    exact (hmem x hx).2 hxy
  · exact hex x y hx hy hxy

end Setup

end RicciGeometry
