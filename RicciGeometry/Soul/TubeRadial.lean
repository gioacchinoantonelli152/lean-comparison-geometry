module

public import RicciGeometry.Soul.TubeRadialAux
public import RicciGeometry.Soul.TangentBundleOps

/-!
# The radial field `Z = -∇(d_S² / 2)` in a tube

Let `TubeData k S ε V` hold (the tubular neighbourhood of radius `ε`). Then
`Z q := -(γ_{V q})'(1)`, the negative of the velocity at time one of the geodesic with initial
vector `V q ∈ νS`, is a vector at `exp (V q) = q` and:

* `contMDiffOn_radialField` -- `Z` is smooth on `U_ε = {d_S < ε}`;
* `norm_radialField` -- `‖Z q‖ = d_S(q)`;
* `hasMFDerivAt_radialCurve` -- `t ↦ exp(e^{-t} v)` is an integral curve of `Z` (for `v ∈ νS`
  with `e^{-t}‖v‖ < ε`), which is the explicit flow `Φ_t(exp v) = exp(e^{-t} v)`;
* `isInwardAt_radialField` -- `Z q` is inward at every `q ∈ U_ε \ S`.

Also `infEDist_expMap_eq`: `d_S(exp v) = ‖v‖` for `v ∈ νS`, `‖v‖ < ε`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter Function Metric Topology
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

/-- The radial vector `-(γ_{V q})'(1)`, as an element of the model space. -/
def radialVec (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) (q : M) : 𝔼 n :=
  -(id (α := 𝔼 n) (geodesicFlow (V q) 1).2)

/-- The radial field `Z q = -(γ_{V q})'(1) ∈ T_{exp (V q)} M` (a vector field once `exp (V q) = q`). -/
def radialField (V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M) (q : M) : TangentSpace 𝓘(ℝ, 𝔼 n) q :=
  radialVec V q

variable {k : ℕ} {S : Set M} {ε : ℝ} {V : M → TangentBundle 𝓘(ℝ, 𝔼 n) M}

theorem radialVec_eq_neg_dExp {q p : M} {w : 𝔼 n} (hV : V q = ⟨p, w⟩) :
    radialVec V q = -(id (α := 𝔼 n) (dExp (E := 𝔼 n) p ((1 : ℝ) • w : 𝔼 n) w)) := by
  have h := curveVel_geodesic_eq_dExp (E := 𝔼 n) p w 1
  unfold radialVec
  rw [hV]
  exact congrArg Neg.neg h

theorem dExp_smul_self_eq (p : M) (w : 𝔼 n) (c : ℝ) :
    (dExp (E := 𝔼 n) p (c • w : 𝔼 n) (c • w : 𝔼 n) : 𝔼 n) =
      c • (dExp (E := 𝔼 n) p (c • w : 𝔼 n) w : 𝔼 n) :=
  (dExp (E := 𝔼 n) p (c • w : 𝔼 n)).map_smul c w

theorem neg_id_smul_neg_id (d : ℝ) (x : 𝔼 n) :
    -(id (α := 𝔼 n) (d • -(id (α := 𝔼 n) x))) = d • id (α := 𝔼 n) x := by
  simp

theorem dExp_neg_eq (p : M) (u x : 𝔼 n) :
    (dExp (E := 𝔼 n) p u (-x : 𝔼 n) : 𝔼 n) = -(dExp (E := 𝔼 n) p u x : 𝔼 n) :=
  map_neg (dExp (E := 𝔼 n) p u) x

theorem radialField_mk_eq {q : M} (hq : expMap (E := 𝔼 n) (V q).proj (V q).2 = q) :
    (⟨q, radialField V q⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) =
      tangentSMul (-1) (geodesicFlow (V q) 1) := by
  refine tangentBundle_mk_congr (E := 𝔼 n) hq.symm ?_
  exact (neg_one_smul ℝ _).symm

/-- `Z` is smooth on the tube. -/
theorem contMDiffOn_radialField (h : TubeData (n := n) k S ε V) :
    ContMDiffOn 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun q ↦ (⟨q, radialField V q⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M))
      {q | Metric.infEDist q S < ENNReal.ofReal ε} := by
  have hg : ContMDiff 𝓘(ℝ, 𝔼 n).tangent 𝓘(ℝ, 𝔼 n).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, 𝔼 n) M ↦ tangentSMul (-1) (geodesicFlow v 1)) :=
    (contMDiff_tangentSMul (n := n) (M := M)).comp
      ((contMDiff_const (c := (-1 : ℝ))).prodMk (contMDiff_geodesicFlow (E := 𝔼 n) 1))
  refine (hg.comp_contMDiffOn h.smoothOn).congr fun q hq ↦ ?_
  exact radialField_mk_eq (h.exp_eq q hq)

/-- `‖Z q‖ = d(q, S)` in the tube. -/
theorem norm_radialField (h : TubeData (n := n) k S ε V) {q : M}
    (hq : Metric.infEDist q S < ENNReal.ofReal ε) :
    @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (radialField V q) = (Metric.infEDist q S).toReal := by
  obtain ⟨p, w, hV⟩ : ∃ (p : M) (w : 𝔼 n), V q = ⟨p, w⟩ := ⟨(V q).proj, (V q).2, rfl⟩
  have hexp : expMap (E := 𝔼 n) p w = q := by
    have := h.exp_eq q hq; rw [hV] at this; exact this
  have hdist : Metric.infEDist q S = ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w) := by
    have := h.dist_eq q hq; rw [hV] at this; exact this
  have h1 := radialVec_eq_neg_dExp (V := V) hV
  have h2 := norm_dExp_self (E := 𝔼 n) (mem_expDomain_of_completeSpace (E := 𝔼 n) p w)
  have hone : ((1 : ℝ) • w : 𝔼 n) = w := one_smul ℝ _
  have h1' : radialVec V q = -(id (α := 𝔼 n) (dExp (E := 𝔼 n) p w w)) := by rw [h1, hone]
  have h3 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (radialVec V q) =
      @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (dExp (E := 𝔼 n) p w w) := by
    rw [h1']
    exact norm_neg _
  have h4 := tangentNorm_congr_point hexp (dExp (E := 𝔼 n) p w w)
  show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (radialVec V q) = _
  rw [h3, ← h4, h2, hdist]
  exact (ENNReal.toReal_ofReal (tnorm_nonneg (E := 𝔼 n) p w)).symm

/-! ### The normal exponential map -/

theorem tangentSMul_mem_normalBundleSet {v : TangentBundle 𝓘(ℝ, 𝔼 n) M}
    (hv : v ∈ normalBundleSet (n := n) k S) (c : ℝ) :
    tangentSMul c v ∈ normalBundleSet (n := n) k S := by
  refine ⟨hv.1, fun w hw ↦ ?_⟩
  have := hv.2 w hw
  show @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ w (c • v.2) = 0
  rw [@inner_smul_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ _ _ w v.2 c, this, mul_zero]

/-- The normal exponential map sends `ν^{<ε}S` into the tube. -/
theorem infEDist_expMap_lt (hε : 0 < ε) {v : TangentBundle 𝓘(ℝ, 𝔼 n) M}
    (hv : v ∈ normalBundleSet (n := n) k S)
    (hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε) :
    Metric.infEDist (expMap (E := 𝔼 n) v.proj v.2) S < ENNReal.ofReal ε := by
  have h1 : Metric.infEDist (expMap (E := 𝔼 n) v.proj v.2) S ≤
      edist (expMap (E := 𝔼 n) v.proj v.2) v.proj :=
    Metric.infEDist_le_edist_of_mem hv.1
  rw [edist_comm] at h1
  exact lt_of_le_of_lt (h1.trans (edist_expMap_le_ofReal (E := 𝔼 n) v.proj v.2))
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 hn)

/-- **`d_S(exp v) = ‖v‖`** for `v ∈ νS` with `‖v‖ < ε`. -/
theorem infEDist_expMap_eq (h : TubeData (n := n) k S ε V) {v : TangentBundle 𝓘(ℝ, 𝔼 n) M}
    (hv : v ∈ normalBundleSet (n := n) k S)
    (hn : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2 < ε) :
    Metric.infEDist (expMap (E := 𝔼 n) v.proj v.2) S =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) v.proj) _ v.2) := by
  have hq := infEDist_expMap_lt h.pos hv hn
  have h1 := h.dist_eq _ hq
  rw [h1, h.left_inv v hv hn]

/-! ### Integral curves -/

/-- **Explicit integral curves**: for `⟨p, w⟩ ∈ νS` and `t` with `e^{-t} ‖w‖ < ε`, the curve
`τ ↦ exp_p(e^{-τ} w)` has velocity `Z` at `τ = t`. -/
theorem hasMFDerivAt_radialCurve (h : TubeData (n := n) k S ε V) {p : M} {w : 𝔼 n}
    (hv : (⟨p, w⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S) {t : ℝ}
    (ht : Real.exp (-t) * @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ w < ε) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼 n)
      (fun τ : ℝ ↦ expMap (E := 𝔼 n) p (Real.exp (-τ) • w : 𝔼 n)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (radialField V (expMap (E := 𝔼 n) p (Real.exp (-t) • w : 𝔼 n)))) := by
  set c : ℝ := Real.exp (-t) with hc
  have hcpos : 0 < c := Real.exp_pos _
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (Real.exp (-τ) • w : 𝔼 n)) ((c * -1) • w) t :=
    ((hasDerivAt_neg' t).exp).smul_const w
  have hd := hasMFDerivAt_expMap_comp (E := 𝔼 n) (p := p) (u := (c • w : 𝔼 n))
    (mem_expDomain_of_completeSpace (E := 𝔼 n) p _) rfl hcurve
  -- the vector `c • w` is in `νS` of norm `< ε`
  have hv' : (⟨p, (c • w : 𝔼 n)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) M) ∈ normalBundleSet (n := n) k S :=
    tangentSMul_mem_normalBundleSet hv c
  have hn' : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) p) _ (c • w : 𝔼 n) < ε := by
    rw [tnorm_smul, abs_of_pos hcpos]; exact ht
  have hV : V (expMap (E := 𝔼 n) p (c • w : 𝔼 n)) = ⟨p, (c • w : 𝔼 n)⟩ :=
    h.left_inv _ hv' hn'
  have h1 := radialVec_eq_neg_dExp (V := V) hV
  have hone : ((1 : ℝ) • (c • w : 𝔼 n) : 𝔼 n) = (c • w : 𝔼 n) := one_smul ℝ _
  have h2 : (dExp (E := 𝔼 n) p (c • w : 𝔼 n) ((c * -1) • w : 𝔼 n) : 𝔼 n) =
      radialVec V (expMap (E := 𝔼 n) p (c • w : 𝔼 n)) := by
    have e : ((c * -1) • w : 𝔼 n) = -(c • w : 𝔼 n) := by rw [mul_neg_one, neg_smul]
    rw [h1, hone, e]
    exact dExp_neg_eq p _ _
  rw [h2] at hd
  exact hd

/-! ### Inwardness -/

/-- **`Z` is inward on `U_ε \ S`** (printed: `⟨Z, c'(0)⟩ = d_S > 0`). -/
theorem isInwardAt_radialField (h : TubeData (n := n) k S ε V) {q : M}
    (hq : Metric.infEDist q S < ENNReal.ofReal ε) (hqS : q ∉ S) :
    IsInwardAt (n := n) S q (radialField V q) := by
  intro u hu hyS
  set d : ℝ := (Metric.infEDist q S).toReal with hd
  set ξ : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨q, u⟩ with hξ
  set y : M := (geodesicFlow ξ d).1 with hy
  have hyS' : y ∈ S := hyS
  set w' : 𝔼 n := -(id (α := 𝔼 n) (geodesicFlow ξ d).2) with hw'
  have hrev : ∀ τ, geodesic (E := 𝔼 n) y w' τ = geodesic (E := 𝔼 n) q u (d - τ) := fun τ ↦
    geodesic_reverse ξ d τ
  have hqexp : expMap (E := 𝔼 n) y (d • w' : 𝔼 n) = q := by
    rw [expMap_smul_eq, hrev, sub_self]
    exact geodesic_zero (E := 𝔼 n) q u
  have hw1 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w' = 1 := by
    have h1 := tnorm_geodesicFlow (E := 𝔼 n) q u d
    have h2 : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ w' =
        @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (geodesicFlow ξ d).2 := norm_neg _
    exact h2.trans (h1.trans hu)
  have hd0 : 0 < d := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ d).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have : y = q := by
        have h00 : d = 0 := h0.symm
        have : geodesic (E := 𝔼 n) q u d = q := by rw [h00]; exact geodesic_zero q u
        exact this
      exact hqS (this ▸ hyS')
  have hfin : Metric.infEDist q S = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal (ne_top_of_lt hq)).symm
  have hseg : (d • w' : 𝔼 n) ∈ segDom (𝔼 n) y := by
    have hle := edist_expMap_le_ofReal (E := 𝔼 n) y (d • w' : 𝔼 n)
    rw [hqexp, tnorm_unit_smul y hw1 hd0.le] at hle
    have hge : ENNReal.ofReal d ≤ edist y q := by
      rw [edist_comm, ← hfin]; exact Metric.infEDist_le_edist_of_mem hyS'
    show edist y (expMap (E := 𝔼 n) y (d • w' : 𝔼 n)) =
      ENNReal.ofReal (@norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (d • w' : 𝔼 n))
    rw [hqexp, tnorm_unit_smul y hw1 hd0.le]
    exact le_antisymm hle hge
  have hmin : ∀ z ∈ S, ENNReal.ofReal d ≤ edist (expMap (E := 𝔼 n) y (d • w' : 𝔼 n)) z := by
    intro z hz
    rw [hqexp, ← hfin]
    exact Metric.infEDist_le_edist_of_mem hz
  have hortho := inner_eq_zero_of_closest (n := n) (k := k) (S := S) hd0 hw1 hseg hmin
  set v₀ : TangentBundle 𝓘(ℝ, 𝔼 n) M := ⟨y, (d • w' : 𝔼 n)⟩ with hv₀
  have hv₀S : v₀ ∈ normalBundleSet (n := n) k S := by
    refine ⟨hyS', fun v hv ↦ ?_⟩
    have h0 := hortho v hv
    have h2 := @inner_smul_right ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ _ _ v w' d
    exact h2.trans (by rw [h0, mul_zero])
  have hdε : d < ε := by
    have := hfin ▸ hq
    exact (ENNReal.ofReal_lt_ofReal_iff h.pos).1 this
  have hv₀n : @norm (TangentSpace 𝓘(ℝ, 𝔼 n) v₀.proj) _ v₀.2 < ε := by
    show @norm (TangentSpace 𝓘(ℝ, 𝔼 n) y) _ (d • w' : 𝔼 n) < ε
    rw [tnorm_unit_smul y hw1 hd0.le]; exact hdε
  have hVq : V (expMap (E := 𝔼 n) y (d • w' : 𝔼 n)) = ⟨y, (d • w' : 𝔼 n)⟩ :=
    h.left_inv v₀ hv₀S hv₀n
  rw [hqexp] at hVq
  have h1 := radialVec_eq_neg_dExp (V := V) hVq
  have hone : ((1 : ℝ) • (d • w' : 𝔼 n) : 𝔼 n) = (d • w' : 𝔼 n) := one_smul ℝ _
  have hvel := curveVel_geodesic_reverse (n := n) (θ := w') (ν := u) hrev
  rw [curveVel_geodesic_eq_dExp y w' d] at hvel
  have hZ : radialVec V q = d • (id (α := 𝔼 n) u) := by
    have : (dExp (E := 𝔼 n) y (d • w' : 𝔼 n) w' : 𝔼 n) = -(id (α := 𝔼 n) u) := hvel
    rw [h1, hone, dExp_smul_self_eq, this]
    exact neg_id_smul_neg_id d u
  show 0 < @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (radialVec V q) u
  rw [hZ]
  have hc : @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ (d • (id (α := 𝔼 n) u) : 𝔼 n) u =
      d * @inner ℝ (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ u u :=
    @real_inner_smul_left (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ _ u u d
  rw [hc, @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, 𝔼 n) q) _ _ u, hu]
  positivity

end RicciGeometry
