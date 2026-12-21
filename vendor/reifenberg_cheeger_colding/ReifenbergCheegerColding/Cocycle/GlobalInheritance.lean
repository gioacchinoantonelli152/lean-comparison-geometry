module

public import ReifenbergCheegerColding.Frozen.IndexedCocycle
public import ReifenbergCheegerColding.Cocycle.GlobalStep
public import ReifenbergCheegerColding.Cocycle.GlobalColourOrder
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import ReifenbergCheegerColding.Frozen.CocycleCompletion
import ReifenbergCheegerColding.Cocycle.Basic
import ReifenbergCheegerColding.Cocycle.DefectStability
import ReifenbergCheegerColding.Metric.IsometryBallIntersection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace ReifenbergCheegerColding

private theorem inheritance_triangle {J : Type*} {G : SimpleGraph J}
    {first second third : J} (hsecond : G.Adj second first)
    (hthird : G.Adj third second) (hdiag : G.Adj third first) :
    ∀ a b : Fin 3, a ≠ b → G.Adj (![first, second, third] a)
      (![first, second, third] b) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.adj_comm]

private theorem inheritance_close {E : Type*} [NormedAddCommGroup E]
    (first second reference : E) (error₁ error₂ : ℝ)
    (hfirst : ‖first - reference‖ ≤ error₁)
    (hsecond : ‖second - reference‖ ≤ error₂) :
    ‖first - second‖ ≤ error₁ + error₂ := by
  have htriangle := dist_triangle first reference second
  rw [dist_eq_norm, dist_eq_norm, dist_comm reference second, dist_eq_norm] at htriangle
  exact htriangle.trans (add_le_add hfirst hsecond)

private theorem inheritance_ball {E : Type*} [NormedAddCommGroup E]
    {first second : E} {radius margin error : ℝ}
    (hsecond : second ∈ Metric.ball 0 (radius - margin))
    (hclose : ‖first - second‖ ≤ error) (herror : error ≤ margin) :
    first ∈ Metric.ball 0 radius := by
  rw [Metric.mem_ball, dist_zero_right] at hsecond ⊢
  have hnorm := norm_add_le (first - second) second
  rw [sub_add_cancel] at hnorm
  linarith

/-- Part 4 of the corrected Theorem 7.5 proof (graph nodes #S-step and its children
#S-unchanged-triples, #S-new-triple, #S-endpoint-membership, #S-old-law,
#S-modified-case, #S-case1, #S-case2-*, #S-spade-proof, #closed-triangle-defect,
#S-prop74-application): if every earlier colour triple is cocyclic for `F` at radius
`r*t`, then after the step for the colour triple `(b₃, b₂, b₁)` every colour triple up
to and including it is cocyclic for `F'` at radius `r'*t`. -/
theorem global_cocycle_inheritance_step
    {n : ℕ} {J : Type*} (G : SimpleGraph J) (N : ℕ) (c : J → Fin N)
    (hproper : ∀ a b : J, G.Adj a b → c a ≠ c b)
    (hnbr : ∀ a : J, Set.InjOn c (G.neighborSet a))
    (t : ℝ) (ht : 0 < t)
    (A : {A : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), A b a hab.symm = (A a b hab).symm})
    (hB : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂), j₁ ≠ j₃ →
        ((A.val j₃ j₂ h₃₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
          ((A.val j₂ j₁ h₂₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
            Metric.ball 0 (8 * t)) ∩ Metric.ball 0 (9 * t)).Nonempty → G.Adj j₃ j₁)
    (β : ℝ)
    (hC : ∀ (j₁ j₂ j₃ : J) (h₂₁ : G.Adj j₂ j₁) (h₃₂ : G.Adj j₃ j₂) (h₃₁ : G.Adj j₃ j₁)
        (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 (10 * t) →
        ‖A.val j₃ j₂ h₃₂ (A.val j₂ j₁ h₂₁ x) - A.val j₃ j₁ h₃₁ x‖ ≤ β * t)
    (F F' : {F : (a b : J) → G.Adj a b →
        (EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) //
      ∀ (a b : J) (hab : G.Adj a b), F b a hab.symm = (F a b hab).symm})
    (ε ε' r r' q : ℝ) (P : ℕ)
    (hβε : β ≤ ε) (hεε' : ε ≤ ε') (hq : 0 < q) (hε'q : 4 * ε' < q) (hε'quarter : ε' < 1 / 4)
    (hr' : r' = r - 2 * q) (hr'8 : 8 < r') (hr : r ≤ 33 / 4)
    (hPr : r' ≤ (1 - 1 / (P : ℝ)) * r)
    (hFclose : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F.val a b hab x - A.val a b hab x‖ ≤ ε * t)
    (hF'close : ∀ (a b : J) (hab : G.Adj a b) (x : EuclideanSpace ℝ (Fin n)),
      ‖F'.val a b hab x - A.val a b hab x‖ ≤ ε' * t)
    (b₁ b₂ b₃ : Fin N) (h₁₂ : b₁ < b₂) (h₂₃ : b₂ < b₃)
    (hunch : ∀ (a b : J) (hab : G.Adj a b),
      ¬ ((c a = b₂ ∧ c b = b₃) ∨ (c a = b₃ ∧ c b = b₂)) → F'.val a b hab = F.val a b hab)
    (hunchT : ∀ (a b : J) (hab : G.Adj a b),
      (¬ ∃ w : J, G.Adj w a ∧ G.Adj w b ∧ c w = b₁) → F'.val a b hab = F.val a b hab)
    (htri : ∀ (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)),
        c (v 0) = b₁ → c (v 1) = b₂ → c (v 2) = b₃ →
        (∀ y : EuclideanSpace ℝ (Fin n),
          y ∉ (F.val (v 1) (v 0) (hv 1 0 (by decide)) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' Metric.ball 0 (r * t) →
          F'.val (v 2) (v 1) (hv 2 1 (by decide)) y = F.val (v 2) (v 1) (hv 2 1 (by decide)) y) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball 0 (r * t) →
          F.val (v 2) (v 1) (hv 2 1 (by decide)) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) =
            F.val (v 2) (v 0) (hv 2 0 (by decide)) x →
          F'.val (v 2) (v 1) (hv 2 1 (by decide)) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x) =
            F.val (v 2) (v 1) (hv 2 1 (by decide)) (F.val (v 1) (v 0) (hv 1 0 (by decide)) x)) ∧
        ∀ hρ : 0 < (1 - 1 / (P : ℝ)) * r * t,
          indexed_cocycle n (triFamily G F' v hv) ⟨(1 - 1 / (P : ℝ)) * r * t, hρ⟩)
    (hS : ∀ a₃ a₂ a₁ : Fin N, a₁ < a₂ → a₂ < a₃ →
        mkColourTriple a₃ a₂ a₁ < mkColourTriple b₃ b₂ b₁ →
        ∀ (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)),
          c (v 0) = a₁ → c (v 1) = a₂ → c (v 2) = a₃ →
          ∀ hρ : 0 < r * t, indexed_cocycle n (triFamily G F v hv) ⟨r * t, hρ⟩) :
    ∀ a₃ a₂ a₁ : Fin N, a₁ < a₂ → a₂ < a₃ →
      mkColourTriple a₃ a₂ a₁ ≤ mkColourTriple b₃ b₂ b₁ →
      ∀ (v : Fin 3 → J) (hv : ∀ a b : Fin 3, a ≠ b → G.Adj (v a) (v b)),
        c (v 0) = a₁ → c (v 1) = a₂ → c (v 2) = a₃ →
        ∀ hρ : 0 < r' * t, indexed_cocycle n (triFamily G F' v hv) ⟨r' * t, hρ⟩ := by
  classical
  have _hproper := hproper
  have _hnbr := hnbr
  by_cases hedge : ∃ a b : J, G.Adj a b
  swap
  · have hempty : ∀ a b : J, ¬ G.Adj a b := by simpa using hedge
    intro a₃ a₂ a₁ ha₁ ha₂ hab v hv
    exact False.elim (hempty (v 0) (v 1) (hv 0 1 (by decide)))
  have hεnonneg : 0 ≤ ε := by
    obtain ⟨a, b, hab⟩ := hedge
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hFclose a b hab 0)) ht
  have hε'nonneg : 0 ≤ ε' := hεnonneg.trans hεε'
  have hrpos : 0 < r := by linarith
  have hRpos : 0 < r - q := by linarith
  have hqR : q < r - q := by linarith
  have hrt : 0 < r * t := mul_pos hrpos ht
  have hRt : 0 < (r - q) * t := mul_pos hRpos ht
  have hqt : 0 < q * t := mul_pos hq ht
  have herror : (ε + ε') * t ≤ q * t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    linarith
  intro a₃ a₂ a₁ ha₁ ha₂ hab v hv cv0 cv1 cv2 hρ
  rcases lt_or_eq_of_le hab with hlt | heq
  swap
  · have heq' : a₃ = b₃ ∧ a₂ = b₂ ∧ a₁ = b₁ := by
      simpa only [mkColourTriple, toLex_inj, Prod.mk.injEq] using heq
    obtain ⟨rfl, rfl, rfl⟩ := heq'
    have hlarge : 0 < (1 - 1 / (P : ℝ)) * r * t :=
      lt_of_lt_of_le hρ (mul_le_mul_of_nonneg_right hPr ht.le)
    exact indexed_cocycle_mono n (triFamily G F' v hv) _ _
      (mul_le_mul_of_nonneg_right hPr ht.le) ((htri v hv cv0 cv1 cv2).2.2 hlarge)
  have hcolours (i : Fin 3) : c (v i) = a₃ ∨ c (v i) = a₂ ∨ c (v i) = a₁ := by
    fin_cases i <;>
      simp_all only [ne_eq, not_false_eq_true, implies_true, IsometryEquiv.image_ball, Metric.mem_ball,
        dist_zero_right, one_div, tsub_le_iff_right, not_or, not_and, and_imp, not_exists, Fin.isValue,
        Set.mem_image_equiv, not_lt, mul_pos_iff_of_pos_right, sub_pos, forall_true_left,
        mul_le_mul_iff_left₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_or,
        or_true]
  by_cases haffected : (∃ i : Fin 3, c (v i) = b₃) ∧
      (∃ i : Fin 3, c (v i) = b₂)
  swap
  · have hfamily : triFamily G F' v hv = triFamily G F v hv := by
      apply Subtype.ext
      funext i j hij
      apply hunch
      intro hedge
      apply haffected
      rcases hedge with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      · exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [hfamily]
    exact indexed_cocycle_mono n (triFamily G F v hv) _ _
      (mul_le_mul_of_nonneg_right (by linarith : r' ≤ r) ht.le)
      (hS a₃ a₂ a₁ ha₁ ha₂ hlt v hv cv0 cv1 cv2 hrt)
  obtain ⟨⟨i₃, hi₃⟩, ⟨i₂, hi₂⟩⟩ := haffected
  have hc₃ := hcolours i₃
  have hc₂ := hcolours i₂
  rw [hi₃] at hc₃
  rw [hi₂] at hc₂
  obtain ⟨he₃, he₂, habottom⟩ :=
    eq_of_lt_of_contains_upper ha₁ ha₂ h₂₃ hlt hc₃ hc₂
  cases he₃
  cases he₂
  have h10 : F'.val (v 1) (v 0) (hv 1 0 (by decide)) =
      F.val (v 1) (v 0) (hv 1 0 (by decide)) := by
    apply hunch
    simp only [cv1, cv0]
    omega
  have h20 : F'.val (v 2) (v 0) (hv 2 0 (by decide)) =
      F.val (v 2) (v 0) (hv 2 0 (by decide)) := by
    apply hunch
    simp only [cv2, cv0]
    omega
  have happrox : ∀ (a b d : Fin 3) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.ball 0 ((r - q) * t) →
      ‖(triFamily G F' v hv).val d b hbd.symm
        ((triFamily G F' v hv).val b a hab.symm x) -
          (triFamily G F' v hv).val d a had.symm x‖ < q * t := by
    intro a b d hab hbd had x hx
    have hx10 : x ∈ Metric.ball 0 (10 * t) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) ht.le) hx
    have hbound := dist_comp_defect_le_of_close_isometries
      (F'.val (v b) (v a) (hv b a hab.symm))
      (F'.val (v d) (v b) (hv d b hbd.symm))
      (F'.val (v d) (v a) (hv d a had.symm))
      (A.val (v b) (v a) (hv b a hab.symm))
      (A.val (v d) (v b) (hv d b hbd.symm))
      (A.val (v d) (v a) (hv d a had.symm)) (ε' * t) (β * t)
      (fun z => by simpa only [dist_eq_norm] using hF'close _ _ _ z)
      (fun z => by simpa only [dist_eq_norm] using hF'close _ _ _ z)
      (fun z => by simpa only [dist_eq_norm] using hF'close _ _ _ z)
      x (by simpa only [dist_eq_norm] using hC _ _ _ _ _ _ x hx10)
    change ‖F'.val (v d) (v b) _ (F'.val (v b) (v a) _ x) -
      F'.val (v d) (v a) _ x‖ < q * t
    rw [dist_eq_norm] at hbound
    have hsmall := mul_lt_mul_of_pos_right hε'q ht
    have hbeta := mul_le_mul_of_nonneg_right (hβε.trans hεε') ht.le
    linarith
  have hone : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ Metric.ball 0 ((r - q) * t) →
      (triFamily G F' v hv).val 1 0 (by decide) x ∈ Metric.ball 0 ((r - q) * t) →
      (triFamily G F' v hv).val 2 1 (by decide)
        ((triFamily G F' v hv).val 1 0 (by decide) x) ∈ Metric.ball 0 ((r - q) * t) →
      (triFamily G F' v hv).val 2 0 (by decide) x =
        (triFamily G F' v hv).val 2 1 (by decide)
          ((triFamily G F' v hv).val 1 0 (by decide) x) := by
    intro x hx hy' hend'
    change F'.val (v 1) (v 0) _ x ∈ Metric.ball 0 ((r - q) * t) at hy'
    change F'.val (v 2) (v 1) _ (F'.val (v 1) (v 0) _ x) ∈
      Metric.ball 0 ((r - q) * t) at hend'
    rw [h10] at hy' hend'
    let y := F.val (v 1) (v 0) (hv 1 0 (by decide)) x
    have hy : y ∈ Metric.ball 0 ((r - q) * t) := hy'
    have hend : F'.val (v 2) (v 1) (hv 2 1 (by decide)) y ∈
      Metric.ball 0 ((r - q) * t) := hend'
    have hxold : x ∈ Metric.ball 0 (r * t) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) ht.le) hx
    have hyold : y ∈ Metric.ball 0 (r * t) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) ht.le) hy
    have hendold : F.val (v 2) (v 1) (hv 2 1 (by decide)) y ∈
        Metric.ball 0 (r * t) := by
      apply inheritance_ball (radius := r * t) (margin := q * t)
        (error := ε * t + ε' * t)
      · simpa only [sub_mul] using hend
      · exact inheritance_close _ _ _ _ _ (hFclose _ _ _ y) (hF'close _ _ _ y)
      · nlinarith [herror]
    have hold : F.val (v 2) (v 0) (hv 2 0 (by decide)) x =
        F.val (v 2) (v 1) (hv 2 1 (by decide)) y :=
      hS b₃ b₂ a₁ ha₁ h₂₃ hlt v hv cv0 cv1 cv2 hrt
        0 1 2 (by decide) (by decide) (by decide) x hxold hyold hendold
    have hpres : F'.val (v 2) (v 1) (hv 2 1 (by decide)) y =
        F.val (v 2) (v 1) (hv 2 1 (by decide)) y := by
      by_cases hcommon : ∃ j₀ : J, G.Adj j₀ (v 2) ∧ G.Adj j₀ (v 1) ∧ c j₀ = b₁
      swap
      · rw [hunchT (v 2) (v 1) (hv 2 1 (by decide)) hcommon]
      obtain ⟨j₀, h03, h02, cj₀⟩ := hcommon
      let w : Fin 3 → J := ![j₀, v 1, v 2]
      have hw : ∀ a b : Fin 3, a ≠ b → G.Adj (w a) (w b) :=
        inheritance_triangle h02.symm (hv 2 1 (by decide)) h03.symm
      have hout := htri w hw cj₀ cv1 cv2
      by_cases himage : y ∈ (F.val (v 1) j₀ h02.symm :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' Metric.ball 0 (r * t)
      swap
      · exact hout.1 y himage
      obtain ⟨z, hz, hzy⟩ := himage
      have hinverse : F.val (v 0) (v 1) (hv 0 1 (by decide)) y = x := by
        dsimp only [y]
        rw [F.property (v 1) (v 0) (hv 1 0 (by decide)), Equiv.symm_apply_apply]
      let Φ := (A.val (v 1) j₀ h02.symm).trans (A.val (v 0) (v 1) (hv 0 1 (by decide)))
      have hΦz : dist (Φ z) x ≤ 2 * (ε * t) := by
        have htriangle := dist_triangle (Φ z)
          (A.val (v 0) (v 1) (hv 0 1 (by decide)) y)
          (F.val (v 0) (v 1) (hv 0 1 (by decide)) y)
        have hfirst : dist (Φ z) (A.val (v 0) (v 1) (hv 0 1 (by decide)) y) ≤ ε * t := by
          change dist (A.val (v 0) (v 1) _ (A.val (v 1) j₀ _ z))
            (A.val (v 0) (v 1) _ y) ≤ ε * t
          rw [(A.val (v 0) (v 1) (hv 0 1 (by decide))).dist_eq, ← hzy, dist_comm,
            dist_eq_norm]
          exact hFclose _ _ _ z
        have hsecond : dist (A.val (v 0) (v 1) (hv 0 1 (by decide)) y)
            (F.val (v 0) (v 1) (hv 0 1 (by decide)) y) ≤ ε * t := by
          rw [dist_comm, dist_eq_norm]
          exact hFclose _ _ _ y
        rw [hinverse] at htriangle hsecond
        linarith
      have hΦzero : ‖Φ 0‖ < 17 * t := by
        have htriangle := dist_triangle (Φ 0) (Φ z) 0
        rw [Φ.dist_eq, dist_zero_left, dist_zero_right, dist_zero_right] at htriangle
        have hnorm := dist_triangle (Φ z) x 0
        rw [dist_zero_right, dist_zero_right] at hnorm
        have hxnorm : ‖x‖ < r * t := by simpa only [Metric.mem_ball, dist_zero_right] using hxold
        have hznorm : ‖z‖ < r * t := by simpa only [Metric.mem_ball, dist_zero_right] using hz
        have hεquarter : ε < 1 / 4 := lt_of_le_of_lt hεε' hε'quarter
        have hscale := mul_lt_mul_of_pos_right hεquarter ht
        have hrscale := mul_le_mul_of_nonneg_right hr ht.le
        linarith
      have h01 : G.Adj (v 0) j₀ := by
        apply hB j₀ (v 1) (v 0) h02.symm (hv 0 1 (by decide))
        · intro he
          have hc : b₁ = a₁ := cj₀.symm.trans ((congrArg c he).trans cv0)
          exact habottom.ne hc.symm
        · obtain ⟨u, hu, hΦu⟩ := exists_mem_ball_image_mem_ball_of_isometry_zero_lt Φ t hΦzero
          exact ⟨Φ u, ⟨⟨A.val (v 1) j₀ h02.symm u,
            ⟨u, hu, rfl⟩, rfl⟩, hΦu⟩⟩
      let u : Fin 3 → J := ![v 0, j₀, v 1]
      have hu : ∀ a b : Fin 3, a ≠ b → G.Adj (u a) (u b) :=
        inheritance_triangle h01.symm h02.symm (hv 1 0 (by decide))
      have hlu : mkColourTriple b₂ b₁ a₁ < mkColourTriple b₃ b₂ b₁ :=
        mkColourTriple_lt_of_top_lt h₂₃
      have hSu := hS b₂ b₁ a₁ habottom h₁₂ hlu u hu cv0 cj₀ cv1 hrt
      have h01z : F.val (v 0) j₀ h01 z = x := by
        have he := hSu 1 2 0 (by decide) (by decide) (by decide) z hz
          (by
            change F.val (v 1) j₀ _ z ∈ Metric.ball 0 (r * t)
            rwa [hzy])
          (by
            change F.val (v 0) (v 1) _ (F.val (v 1) j₀ _ z) ∈ Metric.ball 0 (r * t)
            rwa [hzy, hinverse])
        change F.val (v 0) j₀ _ z = F.val (v 0) (v 1) _ (F.val (v 1) j₀ _ z) at he
        rw [hzy, hinverse] at he
        exact he
      let s : Fin 3 → J := ![v 0, j₀, v 2]
      have hs : ∀ a b : Fin 3, a ≠ b → G.Adj (s a) (s b) :=
        inheritance_triangle h01.symm h03.symm (hv 2 0 (by decide))
      have hls : mkColourTriple b₃ b₁ a₁ < mkColourTriple b₃ b₂ b₁ :=
        mkColourTriple_lt_of_middle_lt h₁₂
      have hSs := hS b₃ b₁ a₁ habottom (lt_trans h₁₂ h₂₃) hls s hs cv0 cj₀ cv2 hrt
      have h03z : F.val (v 2) j₀ h03.symm z =
          F.val (v 2) (v 1) (hv 2 1 (by decide)) y := by
        have he := hSs 1 0 2 (by decide) (by decide) (by decide) z hz
          (by
            change F.val (v 0) j₀ _ z ∈ Metric.ball 0 (r * t)
            rwa [h01z])
          (by
            change F.val (v 2) (v 0) _ (F.val (v 0) j₀ _ z) ∈ Metric.ball 0 (r * t)
            rwa [h01z, hold])
        change F.val (v 2) j₀ _ z = F.val (v 2) (v 0) _ (F.val (v 0) j₀ _ z) at he
        rw [h01z, hold] at he
        exact he
      have hkeep := hout.2.1 z hz (by
        change F.val (v 2) (v 1) _ (F.val (v 1) j₀ _ z) = F.val (v 2) j₀ _ z
        rw [hzy, h03z])
      change F'.val (v 2) (v 1) _ (F.val (v 1) j₀ _ z) =
        F.val (v 2) (v 1) _ (F.val (v 1) j₀ _ z) at hkeep
      rwa [hzy] at hkeep
    change F'.val (v 2) (v 0) _ x = F'.val (v 2) (v 1) _ (F'.val (v 1) (v 0) _ x)
    rw [h20, h10]
    exact hold.trans hpres.symm
  have hresult := indexed_cocycle_sub_of_approximate_of_one_path n
    (triFamily G F' v hv) ⟨(r - q) * t, hRt⟩ (q * t) hqt
    (mul_lt_mul_of_pos_right hqR ht) happrox hone
  have hradius : (r - q) * t - q * t = r' * t := by rw [hr']; ring
  have hradii : (⟨(r - q) * t - q * t, sub_pos.mpr (mul_lt_mul_of_pos_right hqR ht)⟩ :
      {radius : ℝ // 0 < radius}) = ⟨r' * t, hρ⟩ := Subtype.ext hradius
  rwa [hradii] at hresult

end ReifenbergCheegerColding

