module

public import RicciGeometry.Analysis.ChengYauLocalCore
public import RicciGeometry.Manifold.LocalHopfRinow
public import RicciGeometry.Analysis.LocalBarrierAux

/-!
# The Harnack inequality (Theorem 11.3), reading (A): the core with a barrier hypothesis

Copies of `abs_sub_le_of_norm_rgrad_le` and `harnack_of_complete_of_connected` of `Harnack.lean`
with completeness, connectedness and the component reduction replaced by compactness of
`B̄_{2R}(p)`:

* `abs_sub_le_of_norm_rgrad_le_of_isCompact`: FTC along a minimizing geodesic from the local
  Hopf-Rinow theorem `exists_expMap_eq_edist_of_isCompact`;
* `harnack_of_barrier`: the statement of `harnack_of_isCompact` with Calabi's barrier family at
  `ρ = 2R`, `lam = (n - 1) k` as an additional hypothesis `hbar` (internal; discharged by
  `calabiBarrierOn_of_isCompact`).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace RicciGeometry

open IntermediateCurvature

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- **FTC along a local minimizing segment.** If `B̄_{d(x,y)}(y)` is compact and `d(x,y) < ∞`, and
`f` is differentiable with `|∇f| ≤ B` on `B̄_{d(x,y)}(x)`, then `|f(y) − f(x)| ≤ B d(x, y)`. -/
theorem abs_sub_le_of_norm_rgrad_le_of_isCompact [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    {f : M → ℝ} {x y : M} {B : ℝ} (hxy : edist x y ≠ ⊤)
    (hK : IsCompact (closedEBall y (edist x y)))
    (hf : ∀ z ∈ closedEBall x (edist x y), MDiffAt f z ∧ ‖rgrad (E := 𝔼 n) f z‖ ≤ B) :
    |f y - f x| ≤ B * (edist x y).toReal := by
  obtain ⟨v, hv1, hvexp, hd, -⟩ := exists_expMap_eq_edist_of_isCompact (E := 𝔼 n) hxy hK
  set L := @norm (TangentSpace 𝓘(ℝ, 𝔼 n) x) _ v with hLdef
  have hL0 : 0 ≤ L := tnorm_nonneg x v
  have hdom : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ geodesicDomain (E := 𝔼 n) x v := fun t ht ↦
    (ordConnected_geodesicDomain (E := 𝔼 n) x v).out (zero_mem_geodesicDomain x v) hv1 ht
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      expMap (E := 𝔼 n) x (t • v : 𝔼 n) ∈ closedEBall x (edist x y) := by
    intro t ht
    rw [mem_closedEBall', hd]
    have h := edist_expMap_smul_le_of_dom (E := 𝔼 n) x v ht.1 (zero_mem_geodesicDomain x v)
      (hdom t ht)
    rw [expMap_zero_smul] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [ht.2, tnorm_nonneg x v]
  set g : ℝ → ℝ := fun t ↦ f (expMap (E := 𝔼 n) x (t • v : 𝔼 n)) with hg
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (mvfderiv 𝓘(ℝ, 𝔼 n) f (expMap (E := 𝔼 n) x (t • v : 𝔼 n)) (dExp x (t • v) v))
      (Icc 0 1) t :=
    fun t ht ↦ (hasDerivAt_comp_expMap_smul_of_dom (hdom t ht) (hf _ (hmem t ht)).1).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖mvfderiv 𝓘(ℝ, 𝔼 n) f (expMap (E := 𝔼 n) x (t • v : 𝔼 n)) (dExp x (t • v) v)‖ ≤
        B * L := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (abs_mvfderiv_le_norm_rgrad f _ _).trans ?_
    rw [norm_dExp_smul_self (hdom t (Ico_subset_Icc_self ht))]
    exact mul_le_mul_of_nonneg_right (hf _ (hmem t (Ico_subset_Icc_self ht))).2 hL0
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd 1 ⟨zero_le_one, le_rfl⟩
  have g1 : g 1 = f y := by simp only [hg, one_smul, hvexp]
  have g0 : g 0 = f x := by simp only [hg]; rw [expMap_zero_smul]
  rw [g1, g0, Real.norm_eq_abs, sub_zero, mul_one] at key
  rwa [hd, ENNReal.toReal_ofReal hL0]

/-- **Theorem 11.3 (Harnack), reading (A) core**: the statement of `harnack_of_isCompact` with
Calabi's barrier family `hbar` (at `ρ = 2R`, `lam = (n - 1) k`) inserted after `hcpt`. -/
theorem harnack_of_barrier [IsRiemannianManifold 𝓘(ℝ, 𝔼 n) M]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {p : M} {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closedEBall p (ENNReal.ofReal (2 * R))))
    (hbar : ∀ x, x ≠ p → edist p x < ENNReal.ofReal (2 * R) → ∀ η : ℝ, 0 < η →
      ∃ β : M → ℝ, CMDiffAt 2 β x ∧
        (∀ᶠ y in 𝓝 x, (edist p y).toReal ≤ β y) ∧ β x = (edist p x).toReal ∧
        ‖rgrad (E := 𝔼 n) β x‖ ≤ 1 ∧
        rlap (𝔼 n) β x ≤ ((n : ℝ) - 1) / (edist p x).toReal +
          √(((n : ℝ) - 1) * (((n : ℝ) - 1) * k)) + η)
    (hRic : RicciGEOn n M (eball p (ENNReal.ofReal (2 * R))) (-(((n : ℝ) - 1) * k)))
    {u : M → ℝ} (hu : ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ) ∞ u (eball p (ENNReal.ofReal (2 * R))))
    (hpos : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), 0 < u y)
    (hharm : ∀ y ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u y = 0) :
    ∀ x ∈ closedEBall p (ENNReal.ofReal R), ∀ y ∈ closedEBall p (ENNReal.ofReal R),
      u x ≤ Real.exp (harnackConst n * (1 + R * √k)) * u y := by
  intro x hx y hy
  set K := cyLocalConst n * (1 / R + √k) with hK
  have hΔ : ∀ z ∈ eball p (ENNReal.ofReal (2 * R)), rlap (𝔼 n) u z = 0 * u z := fun z hz ↦ by
    rw [hharm z hz, zero_mul]
  have hsub : closedEBall p (ENNReal.ofReal R) ⊆ eball p (ENNReal.ofReal (2 * R)) := fun z hz ↦
    lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  set f : M → ℝ := fun z ↦ Real.log (u z) with hfdef
  have hgrad : ∀ z ∈ closedEBall p (ENNReal.ofReal R),
      MDiffAt f z ∧ ‖rgrad (E := 𝔼 n) f z‖ ≤ K := by
    intro z hz
    have hzU := hsub hz
    have hmd : MDiffAt u z :=
      ((hu z hzU).contMDiffAt (isOpen_eball.mem_nhds hzU)).mdifferentiableAt (by simp)
    have hlog : DifferentiableAt ℝ Real.log (u z) :=
      Real.differentiableAt_log (hpos z hzU).ne'
    refine ⟨hlog.comp_mdifferentiableAt hmd, ?_⟩
    have hb := gradient_estimate_eigen_closedEBall_of_barrier hn hk hR hcpt hbar hRic le_rfl hu hpos
      hΔ hz
    rw [← hK] at hb
    rw [hfdef, rgrad_comp hlog hmd, Real.deriv_log, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hpos z hzU), inv_mul_le_iff₀ (hpos z hzU)]
    linarith
  have hball : ∀ w ∈ closedEBall p (ENNReal.ofReal R),
      |f w - f p| ≤ K * R := by
    intro w hw
    have hpw : edist p w ≤ ENNReal.ofReal R := by rw [edist_comm]; exact hw
    have hne : edist p w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpw
    have hcw : IsCompact (closedEBall w (edist p w)) := by
      refine hcpt.of_isClosed_subset isClosed_closedEBall (fun z hz ↦ ?_)
      rw [mem_closedEBall'] at hz ⊢
      calc edist p z ≤ edist p w + edist w z := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add hpw (hz.trans hpw)
        _ = ENNReal.ofReal (2 * R) := by
            rw [← ENNReal.ofReal_add hR.le hR.le]; congr 1; ring
    have h1 := abs_sub_le_of_norm_rgrad_le_of_isCompact (n := n) (f := f) (x := p) (y := w)
      (B := K) hne hcw (fun z hz ↦ hgrad z (closedEBall_subset_closedEBall hpw hz))
    have hK0 : 0 ≤ K := by have := cyLocalConst_pos n; positivity
    have h2 : (edist p w).toReal ≤ R := ENNReal.toReal_le_of_le_ofReal hR.le hpw
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  have hxy : f x - f y ≤ harnackConst n * (1 + R * √k) := by
    have e : harnackConst n * (1 + R * √k) = 2 * (K * R) := by
      rw [hK, harnackConst]
      field_simp
    have h1 := (abs_le.mp (hball x hx)).2
    have h2 := (abs_le.mp (hball y hy)).1
    linarith
  have hux : u x = Real.exp (f x) := (Real.exp_log (hpos x (hsub hx))).symm
  have huy : u y = Real.exp (f y) := (Real.exp_log (hpos y (hsub hy))).symm
  rw [hux, huy, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end RicciGeometry
