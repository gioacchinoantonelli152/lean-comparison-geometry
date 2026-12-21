module

public import ReifenbergCheegerColding.Calculus.ScaledLocalGlobalization
public import ReifenbergCheegerColding.Calculus.CompositionSecondDerivative
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

open Set
open scoped ContDiff Topology

namespace ReifenbergCheegerColding.A3

def overlap {E : Type*} [NormedAddCommGroup E] (G : E → E) (r : ℝ) : Set E :=
  {x | ‖x‖ < r ∧ ‖G x‖ < r}

theorem isOpen_overlap {E : Type*} [NormedAddCommGroup E]
    {G : E → E} (hG : Continuous G) (r : ℝ) : IsOpen (overlap G r) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt hG.norm continuous_const)

theorem closure_overlap_subset {E : Type*} [NormedAddCommGroup E]
    {G : E → E} (hG : Continuous G) (r : ℝ) :
    closure (overlap G r) ⊆ {x | ‖x‖ ≤ r ∧ ‖G x‖ ≤ r} := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le hG.norm continuous_const)

theorem norm_sub_le_of_fderiv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : Differentiable ℝ G) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (x y : E) :
    ‖G x - G y‖ ≤ L * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hG z)
    (fun z _ => hL z) convex_univ (mem_univ y) (mem_univ x)

theorem overlap_separation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} (hG : Differentiable ℝ G)
    (hGbound : ∀ x, ‖fderiv ℝ G x‖ ≤ 2)
    {r s d : ℝ} (hgap : r + 2 * d ≤ s)
    (hd : 0 ≤ d) (x : E) (hx : x ∈ closure (overlap G r))
    (y : E) (hy : y ∉ overlap G s) : d ≤ dist x y := by
  obtain ⟨hxnorm, hxGnorm⟩ := closure_overlap_subset hG.continuous r hx
  by_contra hdist
  have hdist' : ‖y - x‖ < d := by
    simpa only [dist_eq_norm, norm_sub_rev] using lt_of_not_ge hdist
  have hynorm : ‖y‖ < s := by
    have htriangle := norm_le_norm_sub_add y x
    linarith
  have hyGnorm : ‖G y‖ < s := by
    have htriangle := norm_le_norm_sub_add (G y) (G x)
    have hbound := norm_sub_le_of_fderiv_bound hG hGbound y x
    linarith
  exact hy ⟨hynorm, hyGnorm⟩

theorem overlap_eq_chart_overlap
    {E M : Type*} [NormedAddCommGroup E] {G : E → E}
    {φ ψ : E → M} {R r : ℝ} (hr : r ≤ R)
    (hφ : Set.InjOn φ (Metric.ball 0 R))
    (hG : ∀ x ∈ Metric.ball (0 : E) R,
      (G x ∈ Metric.ball (0 : E) R ↔
        ∃ y ∈ Metric.ball (0 : E) R, φ y = ψ x) ∧
      (G x ∈ Metric.ball (0 : E) R → φ (G x) = ψ x)) :
    overlap G r = {x | ‖x‖ < r ∧ ∃ y, ‖y‖ < r ∧ φ y = ψ x} := by
  ext x
  constructor
  · rintro ⟨hx, hGx⟩
    have hxR : x ∈ Metric.ball (0 : E) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx.trans_le hr
    have hGxR : G x ∈ Metric.ball (0 : E) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hGx.trans_le hr
    exact ⟨hx, G x, hGx, (hG x hxR).2 hGxR⟩
  · rintro ⟨hx, y, hy, heq⟩
    have hxR : x ∈ Metric.ball (0 : E) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx.trans_le hr
    have hyR : y ∈ Metric.ball (0 : E) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy.trans_le hr
    have hGxR := (hG x hxR).1.mpr ⟨y, hyR, heq⟩
    have hGxy := hφ hGxR hyR ((hG x hxR).2 hGxR |>.trans heq.symm)
    exact ⟨hx, hGxy ▸ hy⟩

theorem conjugation_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g H : E → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hH : ContDiff ℝ ∞ H) (hgf : ∀ x, g (f x) = x)
    (hfb : ∀ x, ‖fderiv ℝ f x‖ ≤ 2)
    (hgb : ∀ x, ‖fderiv ℝ g x‖ ≤ 2)
    {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hgsecond : ∀ x, t * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 2)
    (hHb : ∀ x, ‖H x - x‖ ≤ a * t ∧
      ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ E‖ ≤ a) :
    ContDiff ℝ ∞ (fun x => g (H (f x))) ∧
      ∀ x, ‖g (H (f x)) - x‖ ≤ 2 * a * t ∧
        ‖fderiv ℝ (fun y => g (H (f y))) x -
          ContinuousLinearMap.id ℝ E‖ ≤ 8 * a := by
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have hHd := hH.differentiable (by simp)
  have hgDd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiable_one
  have hgDb (x : E) : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 2 / t := by
    exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hgsecond x)
  refine ⟨hg.comp (hH.comp hf), ?_⟩
  intro x
  have hDgf : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) =
      ContinuousLinearMap.id ℝ E := by
    have heq : (fun y => g (f y)) = id := funext hgf
    rw [← fderiv_fun_comp x (hgd (f x)) (hfd x), heq, fderiv_id]
  constructor
  · calc
      ‖g (H (f x)) - x‖ = ‖g (H (f x)) - g (f x)‖ := by rw [hgf x]
      _ ≤ 2 * ‖H (f x) - f x‖ :=
        norm_sub_le_of_fderiv_bound hgd hgb _ _
      _ ≤ 2 * (a * t) := mul_le_mul_of_nonneg_left (hHb (f x)).1 (by norm_num)
      _ = 2 * a * t := by ring
  · have hDgdiff : ‖fderiv ℝ g (H (f x)) - fderiv ℝ g (f x)‖ ≤ 2 * a := by
      calc
        _ ≤ (2 / t) * ‖H (f x) - f x‖ :=
          norm_sub_le_of_fderiv_bound hgDd hgDb _ _
        _ ≤ (2 / t) * (a * t) :=
          mul_le_mul_of_nonneg_left (hHb (f x)).1 (by positivity)
        _ = 2 * a := by field_simp
    have hcomp : DifferentiableAt ℝ (fun y => H (f y)) x :=
      (hHd (f x)).comp x (hfd x)
    rw [fderiv_fun_comp x (hgd (H (f x))) hcomp,
      fderiv_fun_comp x (hHd (f x)) (hfd x)]
    have halg :
        (fderiv ℝ g (H (f x))).comp ((fderiv ℝ H (f x)).comp (fderiv ℝ f x)) -
          ContinuousLinearMap.id ℝ E =
        (fderiv ℝ g (H (f x))).comp
          ((fderiv ℝ H (f x) - ContinuousLinearMap.id ℝ E).comp (fderiv ℝ f x)) +
        (fderiv ℝ g (H (f x)) - fderiv ℝ g (f x)).comp (fderiv ℝ f x) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        sub_add_sub_cancel, hDgf]
    rw [halg]
    calc
      _ ≤ ‖(fderiv ℝ g (H (f x))).comp
          ((fderiv ℝ H (f x) - ContinuousLinearMap.id ℝ E).comp (fderiv ℝ f x))‖ +
          ‖(fderiv ℝ g (H (f x)) - fderiv ℝ g (f x)).comp (fderiv ℝ f x)‖ :=
        norm_add_le _ _
      _ ≤ 2 * (a * 2) + (2 * a) * 2 := by
        apply add_le_add
        · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
          apply mul_le_mul (hgb _) _ (norm_nonneg _) (by norm_num)
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hHb (f x)).2 (hfb x) (norm_nonneg _) ha)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hDgdiff (hfb x) (norm_nonneg _) (mul_nonneg (by norm_num) ha))
      _ = 8 * a := by ring

theorem exists_smooth_pasting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (V : ι → Set E) (F : ι → E → E)
    (hV : ∀ i, IsOpen (V i)) (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (V i))
    (hagree : ∀ i j x, x ∈ V i → x ∈ V j → F i x = F j x)
    {a t : ℝ}
    (hbound : ∀ i x, x ∈ V i → ‖F i x - x‖ ≤ a * t ∧
      ‖fderiv ℝ (F i) x - ContinuousLinearMap.id ℝ E‖ ≤ a) :
    ∃ P : E → E, ContDiffOn ℝ ∞ P (⋃ i, V i) ∧
      (∀ i x, x ∈ V i → P x = F i x) ∧
      ∀ x ∈ ⋃ i, V i, ‖P x - x‖ ≤ a * t ∧
        ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ E‖ ≤ a := by
  classical
  let P : E → E := fun x => if hx : ∃ i, x ∈ V i then F hx.choose x else 0
  have heq (i : ι) (x : E) (hx : x ∈ V i) : P x = F i x := by
    have hex : ∃ j, x ∈ V j := ⟨i, hx⟩
    dsimp only [P]
    rw [dite_eq_left hex]
    exact hagree _ i x hex.choose_spec hx
  have hevent (i : ι) (x : E) (hx : x ∈ V i) : P =ᶠ[𝓝 x] F i := by
    filter_upwards [(hV i).mem_nhds hx] with y hy
    exact heq i y hy
  refine ⟨P, ?_, heq, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ((hF i).contDiffAt ((hV i).mem_nhds hi)).congr_of_eventuallyEq
      (hevent i x hi) |>.contDiffWithinAt
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [heq i x hi, (hevent i x hi).fderiv_eq]
    exact hbound i x hi

theorem exists_pasted_cutoff
    (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ δ < 1 ∧
      ∀ t : ℝ, 0 < t →
      ∀ {ι : Type*} [Finite ι]
        (U V : ι → Set (EuclideanSpace ℝ (Fin n)))
        (F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded (⋃ i, U i) → (∀ i, IsOpen (V i)) →
        (∀ i x, x ∈ closure (U i) → ∀ y, y ∉ V i → η * t ≤ dist x y) →
        (∀ i, ContDiffOn ℝ ∞ (F i) (V i)) →
        (∀ i j x, x ∈ V i → x ∈ V j → F i x = F j x) →
        ∀ a : ℝ, 0 ≤ a → a < δ →
        (∀ i x, x ∈ V i → ‖F i x - x‖ ≤ a * t ∧
          ‖fderiv ℝ (F i) x -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ a) →
        ∃ H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
          ContDiff ℝ ∞ (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
          ContDiff ℝ ∞ (H.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
          (∀ i x, x ∈ U i → H x = F i x) ∧
          (∀ x, ‖H x - x‖ ≤ D * a * t ∧
            ‖fderiv ℝ (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ D * a ∧
            ‖H.symm x - x‖ ≤ D * a * t ∧
            ‖fderiv ℝ (H.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ D * a) := by
  obtain ⟨D, δ, hD, hδ, hδone, hcut⟩ := exists_scaled_local_cutoff_homeomorph n η hη
  refine ⟨D, δ, hD, hδ, hδone, ?_⟩
  intro t ht ι _ U V F hU hV hsep hF hagree a ha hasmall hbound
  obtain ⟨P, hP, hPeq, hPbound⟩ := exists_smooth_pasting V F hV hF hagree hbound
  have hsep' : ∀ x ∈ closure (⋃ i, U i), ∀ y ∉ ⋃ i, V i, η * t ≤ dist x y := by
    intro x hx y hy
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hsep i x hi y (fun hyi => hy (mem_iUnion.mpr ⟨i, hyi⟩))
  obtain ⟨H, hHs, hHis, hHeq, _, _, hHb, _⟩ :=
    hcut t ht (⋃ i, U i) (⋃ i, V i) hU (isOpen_iUnion hV) hsep'
      P hP a ha hasmall hPbound
  refine ⟨H, hHs, hHis, ?_, hHb⟩
  intro i x hx
  have hxV : x ∈ V i := by
    by_contra hn
    have hs := hsep i x (subset_closure hx) x hn
    rw [dist_self] at hs
    exact (not_le_of_gt (mul_pos hη ht)) hs
  exact (hHeq x (subset_closure (mem_iUnion.mpr ⟨i, hx⟩))).trans (hPeq i x hxV)

theorem local_transition
    {E M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ₁ φ₂ : E → M) (ψ₁ ψ₂ : E → M') (f g H T : E → E)
    {t r d a ε : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (haone : a ≤ 1)
    (hε : ε ≤ a) (hrd : r + d ≤ 2 * t) (hsmall : 2 * a * t < d)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hH : ContDiff ℝ ∞ H)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
    (hfb : ∀ x, ‖fderiv ℝ f x‖ ≤ 2)
    (hgb : ∀ x, ‖fderiv ℝ g x‖ ≤ 2)
    (hgs : ∀ x, t * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 2)
    (hHb : ∀ x, ‖H x - x‖ ≤ a * t ∧
      ‖fderiv ℝ H x - ContinuousLinearMap.id ℝ E‖ ≤ a)
    (hchart : ∀ z, ‖z‖ < 2 * t → ‖f z‖ < 2 * t → φ₁ (f z) = φ₂ z)
    (hTs : ContDiffOn ℝ ∞ T (overlap f (r + d)))
    (hTeq : ∀ z ∈ overlap f (r + d), ∀ y, ‖y‖ < 2 * t →
      φ₁ y = φ₂ z → ‖T z‖ < 2 * t ∧ ψ₂ (T z) = ψ₁ y)
    (hTb : ∀ z ∈ overlap f (r + d), ‖T z - z‖ ≤ ε * t ∧
      ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ∃ P : E → E, ContDiffOn ℝ ∞ P (overlap f r) ∧
      (∀ x ∈ overlap f r, ‖P x‖ < 2 * t ∧ ψ₂ (P x) = ψ₁ (H (f x))) ∧
      ∀ x ∈ overlap f r, ‖P x - x‖ ≤ (26 * a) * t ∧
        ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ E‖ ≤ 26 * a := by
  let q : E → E := fun x => g (H (f x))
  obtain ⟨hqs, hqb⟩ := conjugation_bounds f g H hf hg hH hgf hfb hgb ht ha hgs hHb
  have hqmem (x : E) (hx : x ∈ overlap f r) : q x ∈ overlap f (r + d) := by
    constructor
    · have hnorm := norm_le_norm_sub_add (q x) x
      have hbd := (hqb x).1
      dsimp only [q] at hnorm ⊢
      linarith [hx.1]
    · change ‖f (g (H (f x)))‖ < r + d
      rw [hfg]
      have hnorm := norm_le_norm_sub_add (H (f x)) (f x)
      have hbd := (hHb (f x)).1
      have hat : 0 ≤ a * t := mul_nonneg ha ht.le
      linarith [hx.2]
  have hDopen := isOpen_overlap hf.continuous (r + d)
  let P : E → E := fun x => T (q x)
  refine ⟨P, hTs.comp hqs.contDiffOn (fun x hx => hqmem x hx), ?_, ?_⟩
  · intro x hx
    have hqx := hqmem x hx
    have hqnorm := hqx.1.trans_le hrd
    have hfnorm := hqx.2.trans_le hrd
    have heq := hchart (q x) hqnorm hfnorm
    have hfqx : f (q x) = H (f x) := hfg _
    rw [hfqx] at heq hfnorm
    exact hTeq (q x) hqx (H (f x)) hfnorm heq
  · intro x hx
    have hqx := hqmem x hx
    have hTlocal := hTs.contDiffAt (hDopen.mem_nhds hqx)
    have hqd := hqs.differentiable (by simp)
    have hTd := hTlocal.differentiableAt (by simp)
    obtain ⟨hqbzero, hqbfirst⟩ := hqb x
    obtain ⟨hTbzero, hTbfirst⟩ := hTb (q x) hqx
    have hqnorm : ‖fderiv ℝ q x‖ ≤ 8 * a + 1 := by
      exact (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ E)).trans
        (add_le_add hqbfirst ContinuousLinearMap.norm_id_le)
    constructor
    · calc
        ‖P x - x‖ ≤ ‖T (q x) - q x‖ + ‖q x - x‖ := by
          simpa only [dist_eq_norm] using dist_triangle (P x) (q x) x
        _ ≤ ε * t + 2 * a * t := add_le_add hTbzero hqbzero
        _ ≤ (26 * a) * t := by nlinarith [mul_nonneg ha ht.le]
    · change ‖fderiv ℝ (fun y => T (q y)) x - ContinuousLinearMap.id ℝ E‖ ≤ 26 * a
      rw [fderiv_fun_comp x hTd (hqd x)]
      have halg : (fderiv ℝ T (q x)).comp (fderiv ℝ q x) - ContinuousLinearMap.id ℝ E =
          (fderiv ℝ T (q x) - ContinuousLinearMap.id ℝ E).comp (fderiv ℝ q x) +
            (fderiv ℝ q x - ContinuousLinearMap.id ℝ E) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, sub_add_sub_cancel]
      rw [halg]
      calc
        _ ≤ ‖(fderiv ℝ T (q x) - ContinuousLinearMap.id ℝ E).comp (fderiv ℝ q x)‖ +
            ‖fderiv ℝ q x - ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
        _ ≤ a * (8 * a + 1) + 8 * a := by
          apply add_le_add _ hqbfirst
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hTbfirst.trans hε) hqnorm (norm_nonneg _) ha)
        _ ≤ 26 * a := by nlinarith

noncomputable def radius (N : ℕ) (t : ℝ) (k : ℕ) : ℝ := (2 - (k : ℝ) / N) * t

theorem radius_antitone {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i j : ℕ} (hij : i ≤ j) : radius N t j ≤ radius N t i := by
  unfold radius
  have hcast : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg N)) 2) ht

theorem radius_zero (N : ℕ) (t : ℝ) : radius N t 0 = 2 * t := by
  simp only [radius, Nat.cast_zero, zero_div, sub_zero]

theorem radius_step (N : ℕ) (t : ℝ) (k : ℕ) :
    radius N t k = radius N t (k + 1) + t / N := by
  unfold radius
  push_cast
  ring

theorem radius_last {N : ℕ} (hN : 0 < N) (t : ℝ) : radius N t N = t := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [radius, div_self hne, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]

theorem radius_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : radius N t k ≤ 2 * t := by
  simpa only [radius_zero] using radius_antitone (N := N) ht (Nat.zero_le k)

theorem radius_add_le {N k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k) :
    radius N t k + t / N ≤ 2 * t := by
  have heq : k - 1 + 1 = k := by omega
  rw [← heq, ← radius_step]
  exact radius_le ht _

def chartOverlap {E M : Type*} [NormedAddCommGroup E]
    (φ : E → M) (ψ : E → M) (r : ℝ) : Set E :=
  {x | ‖x‖ < r ∧ ∃ y, ‖y‖ < r ∧ φ y = ψ x}

structure ChartData (n N : ℕ) (t ε : ℝ) (ι M M' : Type*) where
  κ : ι → Fin N
  φ : ι → EuclideanSpace ℝ (Fin n) → M
  ψ : ι → EuclideanSpace ℝ (Fin n) → M'
  G : ι → ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  injφ : ∀ j, Set.InjOn (φ j) (Metric.ball 0 (2 * t))
  injψ : ∀ j, Set.InjOn (ψ j) (Metric.ball 0 (2 * t))
  disj : ∀ i j, i ≠ j → κ i = κ j →
    Disjoint (φ i '' Metric.ball 0 (2 * t)) (φ j '' Metric.ball 0 (2 * t))
  transition : ∀ i j,
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), φ i y ≠ φ j x) ∨
    (ContDiff ℝ ∞ (G i j) ∧
      (∀ x, ‖fderiv ℝ (G i j) x‖ ≤ 2) ∧
      (∀ x, t * ‖fderiv ℝ (fderiv ℝ (G i j)) x‖ ≤ 2) ∧
      (∀ x, G j i (G i j x) = x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
        (G i j x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) ↔
          ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), φ i y = φ j x) ∧
        (G i j x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) →
          φ i (G i j x) = φ j x)))
  matching : ∀ i j, κ i < κ j →
    (chartOverlap (φ i) (φ j) (radius N t (κ j))).Nonempty →
    let D := chartOverlap (φ i) (φ j) (radius N t (κ j) + t / N)
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞ T D ∧
      (∀ z ∈ D, ∀ y, ‖y‖ < 2 * t → φ i y = φ j z →
        ‖T z‖ < 2 * t ∧ ψ j (T z) = ψ i y) ∧
      (∀ z ∈ D, ‖T z - z‖ ≤ ε * t ∧
        ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε)

namespace ChartData

variable {n N : ℕ} {t ε : ℝ} {ι M M' : Type*}
variable (X : ChartData n N t ε ι M M')

theorem overlap_mono {r s : ℝ} (hrs : r ≤ s) (i j : ι) :
    chartOverlap (X.φ i) (X.φ j) r ⊆ chartOverlap (X.φ i) (X.φ j) s := by
  rintro x ⟨hx, y, hy, heq⟩
  exact ⟨hx.trans_le hrs, y, hy.trans_le hrs, heq⟩

theorem good_transition (i j : ι)
    (hne : (chartOverlap (X.φ i) (X.φ j) (2 * t)).Nonempty) :
    ContDiff ℝ ∞ (X.G i j) ∧
      (∀ x, ‖fderiv ℝ (X.G i j) x‖ ≤ 2) ∧
      (∀ x, t * ‖fderiv ℝ (fderiv ℝ (X.G i j)) x‖ ≤ 2) ∧
      (∀ x, X.G j i (X.G i j x) = x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
        (X.G i j x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) ↔
          ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), X.φ i y = X.φ j x) ∧
        (X.G i j x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) →
          X.φ i (X.G i j x) = X.φ j x)) := by
  rcases X.transition i j with hdis | hgood
  · obtain ⟨x, hx, y, hy, heq⟩ := hne
    exact False.elim (hdis x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
      y (by simpa only [Metric.mem_ball, dist_zero_right] using hy) heq)
  · exact hgood

theorem overlap_eq (i j : ι)
    (hne : (chartOverlap (X.φ i) (X.φ j) (2 * t)).Nonempty)
    {r : ℝ} (hr : r ≤ 2 * t) :
    chartOverlap (X.φ i) (X.φ j) r = overlap (X.G i j) r := by
  exact (overlap_eq_chart_overlap hr (X.injφ i) (X.good_transition i j hne).2.2.2.2).symm

theorem same_colour (i j : ι) (hκ : X.κ i = X.κ j)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 2 * t) (hy : ‖y‖ < 2 * t)
    (heq : X.φ i x = X.φ j y) : i = j := by
  by_contra hne
  have hi : X.φ i x ∈ X.φ i '' Metric.ball 0 (2 * t) :=
    ⟨x, by simpa only [Metric.mem_ball, dist_zero_right] using hx, rfl⟩
  have hj : X.φ i x ∈ X.φ j '' Metric.ball 0 (2 * t) :=
    ⟨y, by simpa only [Metric.mem_ball, dist_zero_right] using hy, heq.symm⟩
  exact Set.disjoint_left.mp (X.disj i j hne hκ) hi hj

theorem future_map (ht : 0 < t) (i j : ι) (hκ : X.κ i < X.κ j)
    (hne : (chartOverlap (X.φ i) (X.φ j) (radius N t (X.κ j))).Nonempty)
    (H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hHs : ContDiff ℝ ∞ (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    {a : ℝ} (ha : 0 ≤ a) (haone : a ≤ 1) (hεa : ε ≤ a)
    (hsmall : 2 * a * t < t / N)
    (hHb : ∀ x, ‖H x - x‖ ≤ a * t ∧
      ‖fderiv ℝ (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ a) :
    ∃ P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞ P (chartOverlap (X.φ i) (X.φ j) (radius N t (X.κ j))) ∧
      (∀ x ∈ chartOverlap (X.φ i) (X.φ j) (radius N t (X.κ j)),
        ‖P x‖ < 2 * t ∧ ∀ y, ‖y‖ < 2 * t → X.φ i y = X.φ j x →
          X.ψ j (P x) = X.ψ i (H y)) ∧
      ∀ x ∈ chartOverlap (X.φ i) (X.φ j) (radius N t (X.κ j)),
        ‖P x - x‖ ≤ (26 * a) * t ∧
        ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 26 * a := by
  have hr := radius_le (N := N) ht.le (X.κ j)
  have hne₂ := hne.mono (X.overlap_mono hr i j)
  have hne₂rev : (chartOverlap (X.φ j) (X.φ i) (2 * t)).Nonempty := by
    obtain ⟨x, hx, y, hy, heq⟩ := hne₂
    exact ⟨y, hy, x, hx, heq.symm⟩
  obtain ⟨hfs, hfb, _, hgf, hfc⟩ := X.good_transition i j hne₂
  obtain ⟨hgs, hgb, hgsb, hfg, _⟩ := X.good_transition j i hne₂rev
  have hkj : 1 ≤ (X.κ j).val := by have := hκ; omega
  have hrd := radius_add_le (N := N) ht.le hkj
  obtain ⟨T, hTs, hTeq, hTb⟩ := X.matching i j hκ hne
  rw [X.overlap_eq i j hne₂ hrd] at hTs hTeq hTb
  have hchart (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ < 2 * t)
      (hfz : ‖X.G i j z‖ < 2 * t) : X.φ i (X.G i j z) = X.φ j z :=
    (hfc z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).2
      (by simpa only [Metric.mem_ball, dist_zero_right] using hfz)
  obtain ⟨P, hPs, hPeq, hPb⟩ := local_transition (X.φ i) (X.φ j) (X.ψ i) (X.ψ j)
    (X.G i j) (X.G j i) H T ht ha haone hεa hrd hsmall
      hfs hgs hHs hgf hfg hfb hgb hgsb hHb hchart hTs hTeq hTb
  rw [← X.overlap_eq i j hne₂ hr] at hPs hPeq hPb
  refine ⟨P, hPs, ?_, hPb⟩
  intro x hx
  refine ⟨(hPeq x hx).1, ?_⟩
  intro y hy heq
  have hx' := hx
  rw [X.overlap_eq i j hne₂ hr] at hx'
  have hfx := hx'.2.trans_le hr
  have hxy := X.injφ i
    (by simpa only [Metric.mem_ball, dist_zero_right] using hfx)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    ((hchart x (hx'.1.trans_le hr) hfx).trans heq.symm)
  simpa only [hxy] using (hPeq x hx).2

def Compatible (k : ℕ)
    (Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i j, (X.κ i).val < k → (X.κ j).val < k →
    ∀ x y, ‖x‖ < radius N t k → ‖y‖ < radius N t k → X.φ i x = X.φ j y →
      X.ψ i (Hs i x) = X.ψ j (Hs j y)

end ChartData

def SmoothBound {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) (a t : ℝ) : Prop :=
  ContDiff ℝ ∞ (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
    ContDiff ℝ ∞ (H.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
    ∀ x, ‖H x - x‖ ≤ a * t ∧
      ‖fderiv ℝ (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ a ∧
      ‖H.symm x - x‖ ≤ a * t ∧
      ‖fderiv ℝ (H.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ a

theorem SmoothBound.mono {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {a b t : ℝ} (hH : SmoothBound H a t) (ht : 0 ≤ t) (hab : a ≤ b) :
    SmoothBound H b t := by
  refine ⟨hH.1, hH.2.1, ?_⟩
  intro x
  obtain ⟨hz, hd, hiz, hid⟩ := hH.2.2 x
  exact ⟨hz.trans (mul_le_mul_of_nonneg_right hab ht), hd.trans hab,
    hiz.trans (mul_le_mul_of_nonneg_right hab ht), hid.trans hab⟩

theorem exists_induction_constants (n N : ℕ) (hN : 0 < N) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (t ε : ℝ) (_ht : 0 < t) {ι M M' : Type*} [Finite ι]
        (X : ChartData n N t ε ι M M') (k : ℕ) (a : ℝ),
        0 ≤ a → a ≤ 1 → ε ≤ a → 2 * a * t < t / N → 26 * a < δ →
        ∀ Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
          (∀ i, SmoothBound (Hs i) a t) → X.Compatible k Hs →
          ∃ Ks : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
            (∀ i, SmoothBound (Ks i) (B * a) t) ∧ X.Compatible (k + 1) Ks := by
  classical
  let η : ℝ := 1 / (2 * N)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨D, δ, hD, hδ, hδone, hcut⟩ := exists_pasted_cutoff n η hη
  refine ⟨26 * D + 1, δ, by linarith, hδ, hδone, ?_⟩
  intro t ε ht ι M M' _ X k a ha haone hεa hsmall hasmall Hs hHs hcompat
  have hab : a ≤ (26 * D + 1) * a := by nlinarith
  have hnew (j : ι) (hj : (X.κ j).val = k) :
      ∃ K : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        SmoothBound K ((26 * D + 1) * a) t ∧
        ∀ i, (X.κ i).val < k → ∀ x y,
          ‖x‖ < radius N t (k + 1) → ‖y‖ < radius N t (k + 1) →
          X.φ i x = X.φ j y → X.ψ j (K y) = X.ψ i (Hs i x) := by
    let A := {i : ι // (X.κ i).val < k ∧
      (chartOverlap (X.φ i) (X.φ j) (radius N t k)).Nonempty}
    have hp (i : A) := X.future_map ht i.val j (by
      change (X.κ i.val).val < (X.κ j).val
      rw [hj]
      exact i.property.1)
      (by simpa only [hj] using i.property.2) (Hs i.val) (hHs i.val).1
      ha haone hεa hsmall (fun x => ⟨((hHs i.val).2.2 x).1, ((hHs i.val).2.2 x).2.1⟩)
    simp only [hj] at hp
    choose P hPs hPrel hPb using hp
    let U : A → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
      chartOverlap (X.φ i.val) (X.φ j) (radius N t (k + 1))
    let V : A → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
      chartOverlap (X.φ i.val) (X.φ j) (radius N t k)
    have hne (i : A) := i.property.2.mono
      (X.overlap_mono (radius_le ht.le k) i.val j)
    have hV (i : A) : IsOpen (V i) := by
      dsimp only [V]
      rw [X.overlap_eq i.val j (hne i) (radius_le ht.le k)]
      exact isOpen_overlap (X.good_transition i.val j (hne i)).1.continuous _
    have hU : Bornology.IsBounded (⋃ i, U i) := by
      apply (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := radius N t (k + 1))).subset
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      simpa only [Metric.mem_ball, dist_zero_right] using hi.1
    have hsep (i : A) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure (U i))
        (y : EuclideanSpace ℝ (Fin n)) (hy : y ∉ V i) : η * t ≤ dist x y := by
      dsimp only [U] at hx
      dsimp only [V] at hy
      rw [X.overlap_eq i.val j (hne i) (radius_le ht.le (k + 1))] at hx
      rw [X.overlap_eq i.val j (hne i) (radius_le ht.le k)] at hy
      have hgap : radius N t (k + 1) + 2 * (η * t) ≤ radius N t k := by
        rw [radius_step N t k]
        have heq : 2 * (η * t) = t / N := by dsimp only [η]; field_simp
        rw [heq]
      exact overlap_separation ((X.good_transition i.val j (hne i)).1.differentiable (by simp))
        (X.good_transition i.val j (hne i)).2.1 hgap (mul_nonneg hη.le ht.le) x hx y hy
    have hPagree (i l : A) (z : EuclideanSpace ℝ (Fin n))
        (hi : z ∈ V i) (hl : z ∈ V l) : P i z = P l z := by
      have hiV := hi
      have hlV := hl
      obtain ⟨_, yi, hyi, hei⟩ := hi
      obtain ⟨_, yl, hyl, hel⟩ := hl
      have hyi₂ := hyi.trans_le (radius_le ht.le k)
      have hyl₂ := hyl.trans_le (radius_le ht.le k)
      apply X.injψ j
        (by simpa only [Metric.mem_ball, dist_zero_right] using (hPrel i z hiV).1)
        (by simpa only [Metric.mem_ball, dist_zero_right] using (hPrel l z hlV).1)
      rw [(hPrel i z hiV).2 yi hyi₂ hei, (hPrel l z hlV).2 yl hyl₂ hel]
      exact hcompat i.val l.val i.property.1 l.property.1 yi yl hyi hyl (hei.trans hel.symm)
    obtain ⟨K, hKs, hKis, hKeq, hKb⟩ := hcut t ht U V P hU hV hsep hPs hPagree
      (26 * a) (by positivity) hasmall hPb
    have hK : SmoothBound K (D * (26 * a)) t := ⟨hKs, hKis, hKb⟩
    refine ⟨K, hK.mono ht.le (by linarith), ?_⟩
    intro i hi x y hx hy heq
    have hrad := radius_antitone (N := N) ht.le (Nat.le_succ k)
    let index : A := ⟨i, hi, y, hy.trans_le hrad, x, hx.trans_le hrad, heq⟩
    have hyU : y ∈ U index := ⟨hy, x, hx, heq⟩
    have hyV : y ∈ V index := ⟨hy.trans_le hrad, x, hx.trans_le hrad, heq⟩
    rw [hKeq index y hyU]
    exact (hPrel index y hyV).2 x (hx.trans_le (radius_le ht.le (k + 1))) heq
  have hnew' (j : ι) : ∃ K : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      SmoothBound K ((26 * D + 1) * a) t ∧
      ((X.κ j).val = k → ∀ i, (X.κ i).val < k → ∀ x y,
        ‖x‖ < radius N t (k + 1) → ‖y‖ < radius N t (k + 1) →
        X.φ i x = X.φ j y → X.ψ j (K y) = X.ψ i (Hs i x)) := by
    by_cases hj : (X.κ j).val = k
    · obtain ⟨K, hKb, hKeq⟩ := hnew j hj
      exact ⟨K, hKb, fun _ => hKeq⟩
    · exact ⟨Hs j, (hHs j).mono ht.le hab, fun h => False.elim (hj h)⟩
  choose K hK using hnew'
  let Ks := fun j => if (X.κ j).val = k then K j else Hs j
  refine ⟨Ks, ?_, ?_⟩
  · intro j
    dsimp only [Ks]
    split_ifs with hj
    · exact (hK j).1
    · exact (hHs j).mono ht.le hab
  · intro i j hi hj x y hx hy heq
    have hr := radius_antitone (N := N) ht.le (Nat.le_succ k)
    by_cases hik : (X.κ i).val = k
    · by_cases hjk : (X.κ j).val = k
      · have hij : i = j := X.same_colour i j (Fin.ext (hik.trans hjk.symm))
          (hx.trans_le (radius_le ht.le (k + 1))) (hy.trans_le (radius_le ht.le (k + 1))) heq
        subst j
        have hxy : x = y := X.injφ i
          (by simpa only [Metric.mem_ball, dist_zero_right] using hx.trans_le (radius_le ht.le (k + 1)))
          (by simpa only [Metric.mem_ball, dist_zero_right] using hy.trans_le (radius_le ht.le (k + 1))) heq
        rw [hxy]
      · have hjlt : (X.κ j).val < k := by omega
        change X.ψ i ((if (X.κ i).val = k then K i else Hs i) x) =
          X.ψ j ((if (X.κ j).val = k then K j else Hs j) y)
        rw [ite_eq_left hik, ite_eq_right hjk]
        exact (hK i).2 hik j hjlt y x hy hx heq.symm
    · have hilt : (X.κ i).val < k := by omega
      by_cases hjk : (X.κ j).val = k
      · change X.ψ i ((if (X.κ i).val = k then K i else Hs i) x) =
          X.ψ j ((if (X.κ j).val = k then K j else Hs j) y)
        rw [ite_eq_right hik, ite_eq_left hjk]
        exact ((hK j).2 hjk i hilt x y hx hy heq).symm
      · change X.ψ i ((if (X.κ i).val = k then K i else Hs i) x) =
          X.ψ j ((if (X.κ j).val = k then K j else Hs j) y)
        rw [ite_eq_right hik, ite_eq_right hjk]
        exact hcompat i j hilt (by omega) x y (hx.trans_le hr) (hy.trans_le hr) heq

theorem exists_gluing_positive (n N : ℕ) (hN : 0 < N) :
    ∃ C ε₃ : ℝ, 0 < C ∧ 0 < ε₃ ∧
      ∀ (t ε : ℝ), 0 < t → 0 ≤ ε → ε ≤ ε₃ →
      ∀ {ι M M' : Type*} [Finite ι] [Nonempty M'] (X : ChartData n N t ε ι M M'),
        ∃ (h : M → M') (Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
          (∀ i, SmoothBound (Hs i) (C * ε) t) ∧
          ∀ i x, ‖x‖ < t → ‖Hs i x‖ < 2 * t ∧ h (X.φ i x) = X.ψ i (Hs i x) := by
  classical
  obtain ⟨B, δ, hB, hδ, hδone, hstep⟩ := exists_induction_constants n N hN
  let C : ℝ := B ^ N
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hCpos : 0 < C := pow_pos hBpos N
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNRone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : 0 < 100 * (N : ℝ) * C := by positivity
  refine ⟨C, δ / (100 * N * C), hCpos, div_pos hδ hden, ?_⟩
  intro t ε ht hε hsmall ι M M' _ _ X
  let b : ℝ := C * ε
  have hb : 0 ≤ b := mul_nonneg hCpos.le hε
  have hbudget : 100 * (N : ℝ) * b ≤ δ := by
    have h := (le_div_iff₀ hden).mp hsmall
    change 100 * (N : ℝ) * (C * ε) ≤ δ
    linarith only [h]
  have hbδ : 100 * b ≤ δ := by nlinarith
  have hbone : b ≤ 1 := by linarith
  have hbhalf : b ≤ 1 / 2 := by linarith
  have hbsmall : 2 * b * t < t / N := by
    apply (lt_div_iff₀ hNR).mpr
    have h2 : 2 * (N : ℝ) * b < 1 := by linarith
    calc
      2 * b * t * N = (2 * (N : ℝ) * b) * t := by ring
      _ < 1 * t := mul_lt_mul_of_pos_right h2 ht
      _ = t := one_mul t
  have hak (k : ℕ) (hk : k ≤ N) : B ^ k * ε ≤ b :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hk) hε
  have heps (k : ℕ) : ε ≤ B ^ k * ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hB : 1 ≤ B ^ k) hε
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        (∀ i, SmoothBound (Hs i) (B ^ k * ε) t) ∧ X.Compatible k Hs := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Homeomorph.refl _, ?_, ?_⟩
      · intro i
        simp only [pow_zero, one_mul]
        refine ⟨contDiff_id, contDiff_id, ?_⟩
        intro x
        change ‖x - x‖ ≤ ε * t ∧
          ‖fderiv ℝ id x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε ∧
          ‖x - x‖ ≤ ε * t ∧
          ‖fderiv ℝ id x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε
        simp only [sub_self, norm_zero, fderiv_id]
        exact ⟨mul_nonneg hε ht.le, hε, mul_nonneg hε ht.le, hε⟩
      · intro i j hi
        omega
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
      obtain ⟨Hs, hHs, hc⟩ := ih hkN
      have ha : 0 ≤ B ^ k * ε := mul_nonneg (pow_nonneg hBpos.le k) hε
      have haone : B ^ k * ε ≤ 1 := (hak k hkN).trans hbone
      have hasmall : 26 * (B ^ k * ε) < δ := by
        have hle := hak k hkN
        linarith
      have hasep : 2 * (B ^ k * ε) * t < t / N :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hak k hkN) (by norm_num)) ht.le) hbsmall
      obtain ⟨Ks, hKs, hKc⟩ := hstep t ε ht X k (B ^ k * ε)
        ha haone (heps k) hasep hasmall Hs hHs hc
      refine ⟨Ks, ?_, hKc⟩
      have heq : B * (B ^ k * ε) = B ^ (k + 1) * ε := by rw [pow_succ]; ring
      simpa only [heq] using hKs
  obtain ⟨Hs, hHs, hc⟩ := hind N le_rfl
  have hvalues (p : M) : ∃ v : M', ∀ i x, ‖x‖ < t → X.φ i x = p →
      v = X.ψ i (Hs i x) := by
    by_cases hp : ∃ i x, ‖x‖ < t ∧ X.φ i x = p
    · obtain ⟨i, x, hx, heq⟩ := hp
      refine ⟨X.ψ i (Hs i x), ?_⟩
      intro j y hy heq'
      exact hc i j (X.κ i).isLt (X.κ j).isLt x y
        (by simpa only [radius_last hN] using hx)
        (by simpa only [radius_last hN] using hy) (heq.trans heq'.symm)
    · exact ⟨Classical.choice (inferInstance : Nonempty M'),
        fun i x hx heq => False.elim (hp ⟨i, x, hx, heq⟩)⟩
  choose h hh using hvalues
  refine ⟨h, Hs, hHs, ?_⟩
  intro i x hx
  refine ⟨?_, hh (X.φ i x) i x hx rfl⟩
  have htri := norm_le_norm_sub_add (Hs i x) x
  have hz := ((hHs i).2.2 x).1
  have hmul := mul_le_mul_of_nonneg_right hbhalf ht.le
  change ‖Hs i x - x‖ ≤ b * t at hz
  linarith

end ReifenbergCheegerColding.A3

public section

namespace ReifenbergCheegerColding

/-- Provider of `chart_family_gluing_smooth` (identical statement). -/
theorem chart_family_gluing_smooth_proof :
    ∀ (n N : ℕ), ∃ C ε₃ : ℝ, 0 < C ∧ 0 < ε₃ ∧
    ∀ (t ε : ℝ) (_ht : 0 < t) (_hε : 0 ≤ ε) (_hεε₃ : ε ≤ ε₃)
      {ι : Type*} [Finite ι] (κ : ι → Fin N)
      {M M' : Type*} [Nonempty M']
      (ϕ : ι → EuclideanSpace ℝ (Fin n) → M)
      (ψ : ι → EuclideanSpace ℝ (Fin n) → M')
      (_hϕ : ∀ j, Set.InjOn (ϕ j) (Metric.ball 0 (2 * t)))
      (_hψ : ∀ j, Set.InjOn (ψ j) (Metric.ball 0 (2 * t)))
      (_hdisj : ∀ j k : ι, j ≠ k → κ j = κ k →
        Disjoint (ϕ j '' Metric.ball 0 (2 * t)) (ϕ k '' Metric.ball 0 (2 * t)))
      (G : ι → ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (_hG : ∀ j k : ι,
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), ϕ j y ≠ ϕ k x) ∨
        (ContDiff ℝ ∞ (G j k) ∧
          (∀ x, ‖fderiv ℝ (G j k) x‖ ≤ 2) ∧
          (∀ x, t * ‖fderiv ℝ (fderiv ℝ (G j k)) x‖ ≤ 2) ∧
          (∀ x, G k j (G j k x) = x) ∧
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t),
            (G j k x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) ↔
              ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t), ϕ j y = ϕ k x) ∧
            (G j k x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * t) →
              ϕ j (G j k x) = ϕ k x))))
      (_hH : ∀ j₁ j₂ : ι, κ j₁ < κ j₂ →
        (∃ x y : EuclideanSpace ℝ (Fin n),
          ‖x‖ < (2 - ((κ j₂ : ℕ) : ℝ) / N) * t ∧ ‖y‖ < (2 - ((κ j₂ : ℕ) : ℝ) / N) * t ∧
            ϕ j₁ x = ϕ j₂ y) →
        ∀ D : Set (EuclideanSpace ℝ (Fin n)),
          (∀ z, z ∈ D ↔ ‖z‖ < (2 - (((κ j₂ : ℕ) : ℝ) - 1) / N) * t ∧
            ∃ y, ‖y‖ < (2 - (((κ j₂ : ℕ) : ℝ) - 1) / N) * t ∧ ϕ j₁ y = ϕ j₂ z) →
        ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ ∞ T D ∧
          (∀ z ∈ D, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < 2 * t → ϕ j₁ y = ϕ j₂ z →
            ‖T z‖ < 2 * t ∧ ψ j₂ (T z) = ψ j₁ y) ∧
          (∀ z ∈ D, ‖T z - z‖ ≤ ε * t ∧
            ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ ε)),
    ∃ (h : M → M') (Hs : ι → EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
      (∀ j, ContDiff ℝ ∞ (Hs j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∧
        ContDiff ℝ ∞ ((Hs j).symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) ∧
      (∀ (j : ι) (x : EuclideanSpace ℝ (Fin n)),
        ‖Hs j x - x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ (Hs j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ C * ε ∧
        ‖(Hs j).symm x - x‖ ≤ C * ε * t ∧
        ‖fderiv ℝ ((Hs j).symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ C * ε) ∧
      (∀ (j : ι) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ < t →
        ‖Hs j x‖ < 2 * t ∧ h (ϕ j x) = ψ j (Hs j x)) := by
  classical
  intro n N
  by_cases hN : N = 0
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro t ε ht hε hεε₃ ι _ κ M M' _ ϕ ψ hϕ hψ hdisj G hG hH
    have hempty (j : ι) : False := by
      have hj := (κ j).isLt
      omega
    refine ⟨fun _ => Classical.choice (inferInstance : Nonempty M'),
      fun j => False.elim (hempty j), ?_, ?_, ?_⟩
    · intro j
      exact False.elim (hempty j)
    · intro j
      exact False.elim (hempty j)
    · intro j
      exact False.elim (hempty j)
  · obtain ⟨C, ε₃, hC, hε₃, hglue⟩ := A3.exists_gluing_positive n N (Nat.pos_of_ne_zero hN)
    refine ⟨C, ε₃, hC, hε₃, ?_⟩
    intro t ε ht hε hεε₃ ι _ κ M M' _ ϕ ψ hϕ hψ hdisj G hG hH
    let X : A3.ChartData n N t ε ι M M' := {
      κ := κ
      φ := ϕ
      ψ := ψ
      G := G
      injφ := hϕ
      injψ := hψ
      disj := hdisj
      transition := hG
      matching := by
        intro i j hij hne
        obtain ⟨z, hz, y, hy, heq⟩ := hne
        let D := A3.chartOverlap (ϕ i) (ϕ j) (A3.radius N t (κ j) + t / N)
        have hr : A3.radius N t (κ j) + t / N =
            (2 - (((κ j : ℕ) : ℝ) - 1) / N) * t := by
          unfold A3.radius
          ring
        apply hH i j hij ⟨y, z, hy, hz, heq⟩ D
        intro x
        change (‖x‖ < A3.radius N t (κ j) + t / N ∧
          ∃ y, ‖y‖ < A3.radius N t (κ j) + t / N ∧ ϕ i y = ϕ j x) ↔ _
        rw [hr]
    }
    obtain ⟨h, Hs, hHs, heq⟩ := hglue t ε ht hε hεε₃ X
    exact ⟨h, Hs, fun j => ⟨(hHs j).1, (hHs j).2.1⟩,
      fun j x => (hHs j).2.2 x, heq⟩

end ReifenbergCheegerColding
