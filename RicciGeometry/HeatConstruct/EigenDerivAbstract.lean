module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Closed graph for `C^m` representatives (heat-kernel construction)

Abstract setting: a Banach space `X` and a family `u g : V → ℝ` of functions on a Euclidean space
(the chart representatives of `G^j g`), which is a.e.-linear on a ball `B = ball y₀ s` and
such that each `u g` has a `C^m` representative on `B`.  Then, by induction on the order `i ≤ m`
and the closed graph theorem for `g ↦ iteratedFDeriv ℝ i (rep g)|_{closedBall y₀ r}`, the `i`-th
derivative of any `C^i` representative of `u g` on `closedBall y₀ r` is bounded by `C ‖g‖`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff

namespace RicciGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- `f` is a `C^i` representative of `u g` on `ball y₀ s`. -/
def heatEigDRep (u : X → V → ℝ) (y₀ : V) (s : ℝ) (i : ℕ) (g : X) (f : V → ℝ) : Prop :=
  ContDiff ℝ i f ∧ ∀ᵐ y, y ∈ ball y₀ s → f y = u g y

omit [CompleteSpace X] in
theorem heatEigDRep.of_le {u : X → V → ℝ} {y₀ : V} {s : ℝ} {i j : ℕ} {g : X} {f : V → ℝ}
    (h : heatEigDRep u y₀ s j g f) (hij : i ≤ j) : heatEigDRep u y₀ s i g f :=
  ⟨h.1.of_le (by exact_mod_cast hij), h.2⟩

/-- Two continuous functions that agree a.e. on an open ball have the same iterated derivatives on
the ball. -/
theorem heatEigD_jet_eq {f f' : V → ℝ} {y₀ : V} {s : ℝ} (hf : ContinuousOn f (ball y₀ s))
    (hf' : ContinuousOn f' (ball y₀ s)) (h : ∀ᵐ y, y ∈ ball y₀ s → f y = f' y) {y : V} (hy : y ∈ ball y₀ s)
    (j : ℕ) : iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j f' y := by
  have hae : f =ᵐ[volume.restrict (ball y₀ s)] f' := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    exact h
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hf hf'
  have hev : f =ᶠ[𝓝 y] f' := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) heq
  exact (hev.iteratedFDeriv ℝ j).eq_of_nhds

/-- Closed graph for a linear family of continuous `W`-valued functions on a compact space. -/
theorem heatEigD_cg_aux {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [TopologicalSpace K] [CompactSpace K] (Φ : X → K → W) (hΦc : ∀ g, Continuous (Φ g))
    (hadd : ∀ g h, Φ (g + h) = Φ g + Φ h) (hsmul : ∀ (c : ℝ) g, Φ (c • g) = c • Φ g)
    (hclosed : ∀ (g : ℕ → X) (x : X) (F : K → W), Continuous F →
      TendstoUniformly (fun k ↦ Φ (g k)) F atTop → Tendsto g atTop (𝓝 x) → F = Φ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g y, ‖Φ g y‖ ≤ C * ‖g‖ := by
  let T : X →ₗ[ℝ] C(K, W) :=
    { toFun := fun g ↦ ⟨Φ g, hΦc g⟩
      map_add' := fun g h ↦ ContinuousMap.ext fun y ↦ by simp [hadd]
      map_smul' := fun c g ↦ ContinuousMap.ext fun y ↦ by simp [hsmul] }
  have hTc : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T ?_
    intro g x F hg hTg
    have hunif : TendstoUniformly (fun k y ↦ Φ (g k) y) F atTop :=
      ContinuousMap.tendsto_iff_tendstoUniformly.1 hTg
    exact ContinuousMap.ext fun y ↦ congrFun (hclosed g x F F.continuous hunif hg) y
  let Tc : X →L[ℝ] C(K, W) := { toLinearMap := T, cont := hTc }
  refine ⟨‖Tc‖, norm_nonneg _, fun g y ↦ ?_⟩
  calc ‖Φ g y‖ = ‖Tc g y‖ := rfl
    _ ≤ ‖Tc g‖ := (Tc g).norm_coe_le_norm y
    _ ≤ ‖Tc‖ * ‖g‖ := Tc.le_opNorm g

/-- Identification of limits at order `i` (the hypothesis of the closed graph stage). -/
def heatEigDIdent (u : X → V → ℝ) (y₀ : V) (r s : ℝ) (i : ℕ) : Prop :=
  ∀ (g : ℕ → X) (x : X) (fk : ℕ → V → ℝ) (fx : V → ℝ)
    (F : V → ContinuousMultilinearMap ℝ (fun _ : Fin i => V) ℝ),
    (∀ k, heatEigDRep u y₀ s i (g k) (fk k)) → heatEigDRep u y₀ s i x fx →
    Tendsto g atTop (𝓝 x) → ContinuousOn F (closedBall y₀ r) →
    TendstoUniformlyOn (fun k y ↦ iteratedFDeriv ℝ i (fk k) y) F atTop (closedBall y₀ r) →
    ∀ y ∈ ball y₀ r, F y = iteratedFDeriv ℝ i fx y

section Stage

variable (u : X → V → ℝ) (y₀ : V) {r s : ℝ}

/-- One stage: the closed graph argument at order `i`, given the identification of limits. -/
theorem heatEigD_stage (hr : 0 < r) (hrs : r < s) (i : ℕ)
    (hsm : ∀ g, ∃ f, heatEigDRep u y₀ s i g f)
    (hlin : ∀ (g h : X) (c : ℝ), ∀ᵐ y, y ∈ ball y₀ s → u (g + c • h) y = u g y + c * u h y)
    (hident : heatEigDIdent u y₀ r s i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g f, heatEigDRep u y₀ s i g f → ∀ y ∈ closedBall y₀ r,
      ‖iteratedFDeriv ℝ i f y‖ ≤ C * ‖g‖ := by
  have hsm' := hsm
  choose f hf using hsm'
  have hK : closedBall y₀ r ⊆ ball y₀ s := closedBall_subset_ball hrs
  have : CompactSpace (closedBall y₀ r) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- uniqueness of the jets of representatives
  have huniq : ∀ g f', heatEigDRep u y₀ s i g f' → ∀ y ∈ ball y₀ s, ∀ j,
      iteratedFDeriv ℝ j f' y = iteratedFDeriv ℝ j (f g) y := by
    intro g f' h y hy j
    refine heatEigD_jet_eq h.1.continuous.continuousOn (hf g).1.continuous.continuousOn ?_ hy j
    filter_upwards [h.2, (hf g).2] with z h1 h2 hz
    rw [h1 hz, h2 hz]
  have hu0 : ∀ᵐ y, y ∈ ball y₀ s → u 0 y = 0 := by
    filter_upwards [hlin 0 0 1] with y hy hyB
    have := hy hyB
    simp only [smul_zero, add_zero, one_mul] at this
    linarith
  obtain ⟨C, hC0, hC⟩ := heatEigD_cg_aux (X := X) (K := closedBall y₀ r)
    (W := ContinuousMultilinearMap ℝ (fun _ : Fin i => V) ℝ)
    (fun g y ↦ iteratedFDeriv ℝ i (f g) y.1)
    (fun g ↦ ((hf g).1.continuous_iteratedFDeriv (m := i) le_rfl).comp continuous_subtype_val)
    (fun g h ↦ by
      funext y
      have hr' : heatEigDRep u y₀ s i (g + h) (f g + f h) := by
        refine ⟨(hf g).1.add (hf h).1, ?_⟩
        filter_upwards [(hf g).2, (hf h).2, hlin g h 1] with z h1 h2 h3 hz
        have := h3 hz
        rw [one_smul, one_mul] at this
        simp only [Pi.add_apply, h1 hz, h2 hz, this]
      have := huniq _ _ hr' y.1 (hK y.2) i
      show iteratedFDeriv ℝ i (f (g + h)) y.1 = iteratedFDeriv ℝ i (f g) y.1 +
        iteratedFDeriv ℝ i (f h) y.1
      rw [← this, ← iteratedFDeriv_add_apply (hf g).1.contDiffAt (hf h).1.contDiffAt])
    (fun c g ↦ by
      funext y
      have hr' : heatEigDRep u y₀ s i (c • g) (c • f g) := by
        refine ⟨(hf g).1.const_smul c, ?_⟩
        filter_upwards [(hf g).2, hlin 0 g c, hu0] with z h1 h2 h3 hz
        have := h2 hz
        rw [zero_add, h3 hz, zero_add] at this
        simp only [Pi.smul_apply, smul_eq_mul, h1 hz, this]
      have := huniq _ _ hr' y.1 (hK y.2) i
      show iteratedFDeriv ℝ i (f (c • g)) y.1 = c • iteratedFDeriv ℝ i (f g) y.1
      rw [← this, iteratedFDeriv_const_smul_apply (hf g).1.contDiffAt])
    (by
      intro g x F hF hunif hg
      classical
      let F' : V → ContinuousMultilinearMap ℝ (fun _ : Fin i => V) ℝ :=
        fun y ↦ if h : y ∈ closedBall y₀ r then F ⟨y, h⟩ else 0
      have hF'v : ∀ y : closedBall y₀ r, F' y.1 = F y := fun y ↦ by simp only [F']; exact dif_pos y.2
      have hF'c : ContinuousOn F' (closedBall y₀ r) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hF.congr fun y ↦ (hF'v y).symm
      have hF'u : TendstoUniformlyOn (fun k y ↦ iteratedFDeriv ℝ i (f (g k)) y) F' atTop
          (closedBall y₀ r) := by
        rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
        have hFF : (F' ∘ Subtype.val : closedBall y₀ r → _) = F :=
          funext hF'v
        rw [hFF]
        exact hunif
      have hid := hident g x (fun k ↦ f (g k)) (f x) F' (fun k ↦ hf (g k)) (hf x) hg hF'c hF'u
      have hext : EqOn F' (iteratedFDeriv ℝ i (f x)) (closedBall y₀ r) := by
        refine Set.EqOn.of_subset_closure hid hF'c ?_ ball_subset_closedBall ?_
        · exact (((hf x).1.continuous_iteratedFDeriv (m := i) le_rfl)).continuousOn
        · rw [closure_ball y₀ hr.ne']
      funext y
      have := hext y.2
      rw [hF'v y] at this
      exact this)
  refine ⟨C, hC0, fun g f' h y hy ↦ ?_⟩
  have e := huniq g f' h y (hK hy) i
  rw [e]
  exact hC g ⟨y, hy⟩


omit [CompleteSpace X] in
/-- Identification of limits at order `0` (a.e. convergence of a subsequence). -/
theorem heatEigD_ident_zero (hrs : r < s)
    (hconv : ∀ (g : ℕ → X) (x : X), Tendsto g atTop (𝓝 x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y, y ∈ ball y₀ s → Tendsto (fun k ↦ u (g (φ k)) y) atTop (𝓝 (u x y))) :
    heatEigDIdent u y₀ r s 0 := by
  intro g x fk fx F hg hx hgx hFc hunif y hy
  let z : Fin 0 → V := fun j ↦ j.elim0
  have hev : Continuous (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ℝ ↦ A z) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℝ z).continuous
  have hpt : ∀ w ∈ closedBall y₀ r, Tendsto (fun k ↦ fk k w) atTop (𝓝 (F w z)) := by
    intro w hw
    have := (hev.tendsto _).comp (hunif.tendsto_at hw)
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  obtain ⟨φ, hφ, hae⟩ := hconv g x hgx
  have h1 : ∀ᵐ w, ∀ k, w ∈ ball y₀ s → fk k w = u (g k) w := ae_all_iff.2 fun k ↦ (hg k).2
  have hae2 : ∀ᵐ w, w ∈ ball y₀ r → F w z = fx w := by
    filter_upwards [h1, hae, hx.2] with w w1 w2 w3 hw
    have hws := ball_subset_ball hrs.le hw
    have t1 : Tendsto (fun k ↦ fk (φ k) w) atTop (𝓝 (fx w)) := by
      rw [w3 hws]
      exact (w2 hws).congr fun k ↦ (w1 (φ k) hws).symm
    exact tendsto_nhds_unique ((hpt w (ball_subset_closedBall hw)).comp hφ.tendsto_atTop) t1
  have hc1 : ContinuousOn (fun w ↦ F w z) (ball y₀ r) :=
    (hev.comp_continuousOn hFc).mono ball_subset_closedBall
  have hae3 : (fun w ↦ F w z) =ᵐ[volume.restrict (ball y₀ r)] fx := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    exact hae2
  have heq := Measure.eqOn_open_of_ae_eq hae3 isOpen_ball hc1 hx.1.continuous.continuousOn
  refine ContinuousMultilinearMap.ext fun w ↦ ?_
  have hw : w = z := Subsingleton.elim _ _
  rw [hw, iteratedFDeriv_zero_apply]
  exact heq hy

/-- Identification of limits at order `i + 1`, given the bound at order `i`. -/
theorem heatEigD_ident_succ (i : ℕ)
    (hlin : ∀ (g h : X) (c : ℝ), ∀ᵐ y, y ∈ ball y₀ s → u (g + c • h) y = u g y + c * u h y)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ g f, heatEigDRep u y₀ s i g f → ∀ y ∈ closedBall y₀ r,
      ‖iteratedFDeriv ℝ i f y‖ ≤ C * ‖g‖) :
    heatEigDIdent u y₀ r s (i + 1) := by
  obtain ⟨C, hC0, hC⟩ := hS
  intro g x fk fx F hg hx hgx hFc hunif y hy
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) ℝ
  have hgi : ∀ k, heatEigDRep u y₀ s i (g k) (fk k) := fun k ↦ (hg k).of_le (Nat.le_succ i)
  have hxi := hx.of_le (Nat.le_succ i)
  have hpt : ∀ w ∈ ball y₀ r, Tendsto (fun k ↦ iteratedFDeriv ℝ i (fk k) w) atTop
      (𝓝 (iteratedFDeriv ℝ i fx w)) := by
    intro w hw
    have hwK := ball_subset_closedBall hw
    have hd : ∀ k, heatEigDRep u y₀ s i (g k + (-1 : ℝ) • x) (fk k - fx) := fun k ↦
      ⟨(hgi k).1.sub hxi.1, by
        filter_upwards [(hg k).2, hx.2, hlin (g k) x (-1)] with z h1 h2 h3 hz
        simp only [Pi.sub_apply, h1 hz, h2 hz, h3 hz]
        ring⟩
    have hb : ∀ k, ‖iteratedFDeriv ℝ i (fk k) w - iteratedFDeriv ℝ i fx w‖ ≤ C * ‖g k - x‖ := by
      intro k
      have := hC _ _ (hd k) w hwK
      rw [iteratedFDeriv_sub_apply (hgi k).1.contDiffAt hxi.1.contDiffAt] at this
      have e : g k + (-1 : ℝ) • x = g k - x := by simp [sub_eq_add_neg]
      rwa [e] at this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) hb ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hgx).const_mul C
  have hf : ∀ k, ∀ w ∈ ball y₀ r,
      HasFDerivAt (iteratedFDeriv ℝ i (fk k)) (L (iteratedFDeriv ℝ (i + 1) (fk k) w)) w := by
    intro k w _
    have hd := ((hg k).1.differentiable_iteratedFDeriv (m := i)
      (by exact_mod_cast Nat.lt_succ_self i) w).hasFDerivAt
    convert hd using 1
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp [L]
  have hderiv : HasFDerivAt (iteratedFDeriv ℝ i fx) (L (F y)) y :=
    hasFDerivAt_of_tendstoUniformlyOn (f := fun k ↦ iteratedFDeriv ℝ i (fk k))
      (f' := fun k w ↦ L (iteratedFDeriv ℝ (i + 1) (fk k) w)) (g' := fun w ↦ L (F w))
      isOpen_ball
      (L.lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn (hunif.mono ball_subset_closedBall))
      hf hpt hy
  calc F y = L.symm (L (F y)) := (L.symm_apply_apply _).symm
    _ = L.symm (fderiv ℝ (iteratedFDeriv ℝ i fx) y) := by rw [hderiv.fderiv]
    _ = iteratedFDeriv ℝ (i + 1) fx y := by rw [iteratedFDeriv_succ_eq_comp_left]; rfl

/-- **Abstract bound.** The `m`-th derivative of a `C^m` representative of `u g` on
`closedBall y₀ r` is bounded by `C ‖g‖`. -/
theorem heatEigD_abstract (hr : 0 < r) (hrs : r < s)
    (hlin : ∀ (g h : X) (c : ℝ), ∀ᵐ y, y ∈ ball y₀ s → u (g + c • h) y = u g y + c * u h y)
    (hconv : ∀ (g : ℕ → X) (x : X), Tendsto g atTop (𝓝 x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ y, y ∈ ball y₀ s → Tendsto (fun k ↦ u (g (φ k)) y) atTop (𝓝 (u x y))) :
    ∀ (m : ℕ), (∀ g, ∃ f, heatEigDRep u y₀ s m g f) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g f, heatEigDRep u y₀ s m g f → ∀ y ∈ closedBall y₀ r,
      ‖iteratedFDeriv ℝ m f y‖ ≤ C * ‖g‖ := by
  intro m
  induction m with
  | zero =>
    intro hsm
    exact heatEigD_stage u y₀ hr hrs 0 hsm hlin (heatEigD_ident_zero u y₀ hrs hconv)
  | succ m ih =>
    intro hsm
    have ih' := ih fun g ↦ by
      obtain ⟨f, hf⟩ := hsm g
      exact ⟨f, hf.of_le (Nat.le_succ m)⟩
    exact heatEigD_stage u y₀ hr hrs (m + 1) hsm hlin (heatEigD_ident_succ u y₀ m hlin ih')

end Stage

end RicciGeometry
