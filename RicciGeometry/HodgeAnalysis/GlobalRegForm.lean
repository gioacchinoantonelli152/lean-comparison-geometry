module

public import RicciGeometry.HodgeAnalysis.ChartSystemForm
public import RicciGeometry.HodgeAnalysis.AtlasNormL2
public import RicciGeometry.Forms.AdjointAux

/-!
# The glued form and the chart pieces of the difference

For a chart-ball atlas `P` and chart-local component functions `u j K` (smooth on the ball of radius
`2 rad j`) put `ψ_{jK} = (χ_j ∘ Ψ_j) · u j K` on that ball (zero elsewhere); `grPsi`.  Then
`grTest P j u = ∑_K ψ_{jK} e^K` (a smooth form supported in chart `j`), the glued form is
`∑_j grTest P j (u j)`, and for a sequence `γ_k` the pieces
`grW P j u γ_k = χ_j γ_k - grTest P j u` have the components `χ_j (b_K - u_K)` (`chartComp_grW`) and
sum over `j` to `γ_k - ∑_j grTest`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u

set_option linter.unusedSectionVars false

namespace RicciGeometry

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (𝔼 n) M]
  [IsManifold 𝓘(ℝ, 𝔼 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, 𝔼 n) ∞ (𝔼 n) (fun x : M ↦ TangentSpace 𝓘(ℝ, 𝔼 n) x)]

/-- A finite sum of smooth forms (as a pointwise sum) is smooth. -/
theorem isSmoothForm_sum_fun {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Form (𝔼 n) M p)
    (h : ∀ i ∈ s, IsSmoothForm (f i)) : IsSmoothForm (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isSmoothForm_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

section Piece

variable (P : ChartPOU n M) (j : Fin P.N) {q : ℕ}

/-- `ψ_K = (χ_j ∘ Ψ_j) · u_K` on `ball (ctr j) (2 rad j)`, `0` elsewhere. -/
def grPsi (u : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ) (K : Set.powersetCard (Fin n) q) :
    (𝔼 n) → ℝ :=
  (ball (P.ctr j) (2 * P.rad j)).indicator fun y ↦
    P.chi j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y) * u K y

variable (u : Set.powersetCard (Fin n) q → (𝔼 n) → ℝ) (K : Set.powersetCard (Fin n) q)

theorem grPsi_apply_of_mem {y : 𝔼 n} (hy : y ∈ ball (P.ctr j) (2 * P.rad j)) :
    grPsi P j u K y = P.chi j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y) * u K y :=
  indicator_of_mem hy _

theorem grPsi_eq_zero_of_notMem
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target) {y : 𝔼 n}
    (hy : y ∉ closedBall (P.ctr j) (P.rad j)) : grPsi P j u K y = 0 := by
  by_cases h : y ∈ ball (P.ctr j) (2 * P.rad j)
  · rw [grPsi_apply_of_mem P j u K h, P.chi_symm_eq_zero_of_notMem j hy (hB h), zero_mul]
  · exact indicator_of_notMem h _

theorem tsupport_grPsi_subset
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target) :
    tsupport (grPsi P j u K) ⊆ closedBall (P.ctr j) (P.rad j) :=
  closure_minimal (fun y hy ↦ by
    by_contra h
    exact hy (grPsi_eq_zero_of_notMem P j u K hB h)) isClosed_closedBall

theorem hasCompactSupport_grPsi
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target) :
    HasCompactSupport (grPsi P j u K) :=
  HasCompactSupport.intro (isCompact_closedBall _ _) fun _ hy ↦
    grPsi_eq_zero_of_notMem P j u K hB hy

theorem contDiff_grPsi
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target)
    (hu : ContDiffOn ℝ ∞ (u K) (ball (P.ctr j) (2 * P.rad j))) : ContDiff ℝ ∞ (grPsi P j u K) := by
  have hchi : ContDiffOn ℝ ∞ (fun y ↦ P.chi j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y))
      (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target :=
    contMDiffOn_iff_contDiffOn.mp
      ((P.contMDiff_chi j).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼 n)) (P.pt j)))
  have hF := (hchi.mono hB).mul hu
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hK : y ∈ closedBall (P.ctr j) (P.rad j)
  · have hy : y ∈ ball (P.ctr j) (2 * P.rad j) :=
      closedBall_subset_ball (by linarith [P.rad_pos j]) hK
    refine ((hF y hy).contDiffAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact grPsi_apply_of_mem P j u K hy'
  · have : grPsi P j u K =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hK] with y' hy'
      exact grPsi_eq_zero_of_notMem P j u K hB hy'
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The smooth form `∑_K ψ_K e^K`. -/
def grTest : Form (𝔼 n) M q := fun z ↦
  ∑ K, chartTestForm (P.pt j) K (grPsi P j u K) z

theorem isSmoothForm_grTest
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target)
    (hu : ∀ K, ContDiffOn ℝ ∞ (u K) (ball (P.ctr j) (2 * P.rad j))) :
    IsSmoothForm (grTest P j u) :=
  isSmoothForm_sum_fun _ _ fun K _ ↦ isSmoothForm_chartTestForm (P.pt j) K
    (contDiff_grPsi P j u K hB (hu K)) (hasCompactSupport_grPsi P j u K hB)
    ((tsupport_grPsi_subset P j u K hB).trans ((P.closedBall_subset j)))

/-- The piece `χ_j γ - ∑_K ψ_K e^K` of the difference. -/
def grW (γ : Form (𝔼 n) M q) : Form (𝔼 n) M q := fun z ↦ P.chi j z • γ z - grTest P j u z

theorem isSmoothForm_grW {γ : Form (𝔼 n) M q} (hγ : IsSmoothForm γ)
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target)
    (hu : ∀ K, ContDiffOn ℝ ∞ (u K) (ball (P.ctr j) (2 * P.rad j))) :
    IsSmoothForm (grW P j u γ) :=
  (IsSmoothForm.smul_fun (P.chi j) (P.contMDiff_chi j) hγ).sub (isSmoothForm_grTest P j u hB hu)

theorem grW_eq_zero (γ : Form (𝔼 n) M q)
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target) {z : M}
    (hz : z ∉ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm '' closedBall (P.ctr j) (P.rad j)) :
    grW P j u γ z = 0 := by
  have h1 : P.chi j z = 0 :=
    P.chi_eq_zero_of_notMem_image fun h ↦ hz (image_mono ball_subset_closedBall h)
  have h2 : grTest P j u z = 0 := by
    unfold grTest
    refine Finset.sum_eq_zero fun K _ ↦ chartTestForm_eq_zero (P.pt j) K (fun y hy ↦
      image_eq_zero_of_notMem_tsupport hy) fun h ↦ hz (image_mono
        (tsupport_grPsi_subset P j u K hB) h)
  unfold grW
  rw [h1, h2, zero_smul, sub_zero]

theorem chartComp_grW (γ : Form (𝔼 n) M q) {y : 𝔼 n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target) :
    chartComp (P.pt j) K (grW P j u γ) y =
      P.chi j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y) * chartComp (P.pt j) K γ y -
        grPsi P j u K y := by
  have hz := (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).map_target hy
  have hφ := (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).right_inv hy
  have hT : ∀ J : Set.powersetCard (Fin n) q,
      chartTestForm (P.pt j) J (grPsi P j u J)
        ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y)
        (fun l ↦ orthoFrame (P.pt j) (emb K l) ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y)) =
      grPsi P j u J y * (if J = K then 1 else 0) := fun J ↦ by
    rw [chartTestForm_frame (P.pt j) J K (grPsi P j u J) hz, hφ]
  unfold chartComp grW grTest
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun J _ ↦ hT J)]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem chartComp_grW_sq_le (γ : Form (𝔼 n) M q) {y : 𝔼 n}
    (hy : y ∈ ball (P.ctr j) (2 * P.rad j))
    (hB : ball (P.ctr j) (2 * P.rad j) ⊆ (extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).target) :
    (chartComp (P.pt j) K (grW P j u γ) y) ^ 2 ≤
      (chartComp (P.pt j) K γ y - u K y) ^ 2 := by
  rw [chartComp_grW P j u K γ (hB hy), grPsi_apply_of_mem P j u K hy]
  have h0 := P.chi_nonneg j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y)
  have h1 := P.chi_le_one j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y)
  set c := P.chi j ((extChartAt 𝓘(ℝ, 𝔼 n) (P.pt j)).symm y)
  have : c * chartComp (P.pt j) K γ y - c * u K y = c * (chartComp (P.pt j) K γ y - u K y) := by
    ring
  rw [this, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

end Piece

end RicciGeometry
