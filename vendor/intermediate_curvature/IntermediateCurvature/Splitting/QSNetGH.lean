module

public import IntermediateCurvature.Splitting.QSNetMap

/-!
# The net map is a GH approximation (pure metric part)

* `ghClose_of_source_margin`: density with preimages slightly outside `B̄_T(a)` is repaired by
  approximate segments **in the source** (the target `ℝᵏ × Y₀` has no segments, `Y₀` is finite).
* **`IsQSNet.exists_map`**: under `IsQSNet`, the net map `x ↦ (v j, a j)` is `GHClose` at radius
  `R`, its first component is `u` up to `ε`, and `Y₀` has `ε`-midpoints on `B̄_{Rg}(a₀)`, with
  `ε = qsNetErr L e e₂ W r`. Only off-diagonal instances enter.
* `coveredBy_fibre`: a covering of `B̄_R(a₀) ∩ Y₀` by `θ/2`-balls of `X` gives a covering by
  `θ`-balls of `Y₀`.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace IntermediateCurvature


variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- **Concentric restriction with a margin in the source.** -/
theorem ghClose_of_source_margin (hX : HasApproxSegments X) {f : X → Y} {a : X} {b : Y}
    {S : Set X} {T δ η ε : ℝ} (hS : closedBall a T ⊆ S) (h1 : dist (f a) b ≤ ε)
    (h2 : DistortionLE f S η)
    (h3 : ∀ y ∈ closedBall b T, ∃ x ∈ S, dist x a ≤ T + δ ∧ dist (f x) y ≤ η)
    (hη : 0 < η) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hε : δ + 3 * η ≤ ε) : GHClose f a b T ε := by
  refine ⟨h1, h2.mono hS (by linarith), fun y hy => ?_⟩
  obtain ⟨x, hxS, hxa, hxy⟩ := h3 y hy
  by_cases hxT : dist a x ≤ T
  · exact ⟨x, by rw [mem_closedBall, dist_comm]; exact hxT, by linarith⟩
  push Not at hxT
  obtain ⟨z, hz1, hz2⟩ := hX a x T hT hxT.le η hη
  have hzS : z ∈ S := hS (by rw [mem_closedBall, dist_comm]; exact hz1)
  refine ⟨z, by rw [mem_closedBall, dist_comm]; exact hz1, ?_⟩
  have k1 := h2.dist_map_le hzS hxS
  have k2 := dist_triangle (f z) (f x) y
  rw [dist_comm a x] at hz2
  linarith

variable {k : ℕ} {ι : Type*} [Fintype ι]

/-- A covering of `B̄_R(a₀) ∩ Y₀` by `θ/2`-balls of `X` gives a covering of the ball of `Y₀` by
`θ`-balls centred in `Y₀`. -/
theorem exists_cover_fibre (Y₀ : Finset X) {a₀ : X} (ha₀ : a₀ ∈ Y₀) {R θ : ℝ} (s : Finset X)
    (hs : closedBall a₀ R ∩ (Y₀ : Set X) ⊆ ⋃ c ∈ s, closedBall c (θ / 2)) :
    ∃ s' : Finset Y₀, s'.card ≤ s.card ∧
      closedBall (⟨a₀, ha₀⟩ : Y₀) R ⊆ ⋃ c ∈ s', closedBall c θ := by
  classical
  -- for each centre meeting `Y₀`, a point of `Y₀` in its ball
  let g : X → Y₀ := fun c =>
    if h : ∃ y : Y₀, dist (y : X) c ≤ θ / 2 then h.choose else ⟨a₀, ha₀⟩
  refine ⟨s.image g, Finset.card_image_le, fun y hy => ?_⟩
  rw [mem_closedBall, Subtype.dist_eq] at hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hs ⟨mem_closedBall.2 hy, Finset.mem_coe.2 y.2⟩)
  rw [mem_closedBall] at hyc
  have hex : ∃ y' : Y₀, dist (y' : X) c ≤ θ / 2 := ⟨y, hyc⟩
  refine mem_iUnion₂.2 ⟨g c, Finset.mem_image_of_mem _ hc, ?_⟩
  have hg : g c = hex.choose := dite_eq_left hex
  rw [mem_closedBall, Subtype.dist_eq, hg]
  have := hex.choose_spec
  linarith [dist_triangle (y : X) c (hex.choose : X), dist_comm (hex.choose : X) c]

namespace IsQSNet

variable {u : X → EuclideanSpace ℝ (Fin k)} {T : (EuclideanSpace ℝ (Fin k)) → X → X} {q : X} {zt a : ι → X} {v : ι → EuclideanSpace ℝ (Fin k)} {D : Set (EuclideanSpace ℝ (Fin k))}
  {r L e e₂ W Rl Rn R : ℝ}

omit [Fintype ι] in
/-- Comparison of net distances: `|d(z̃ j, z̃ j') - |(v j, a j) - (v j', a j')|| ≤ √E`. -/
theorem abs_dist_net_sub_le (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) (j j' : ι) :
    |dist (zt j) (zt j') - √(dist (a j) (a j') ^ 2 + ‖v j - v j'‖ ^ 2)| ≤
      √(2 * e₂ + 8 * W * e) := by
  by_cases hjj : j = j'
  · subst hjj; simp
  have := h.abs_dist_sub_le hjj (h.vD j')
  rwa [h.Ta, dist_comm (a j') (a j)] at this

omit [Fintype ι] in
theorem norm_v_sub_le (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) {j : ι} {x : X}
    (hx : x ∈ closedBall q Rn) (hxj : dist x (zt j) ≤ r) (hL : 0 ≤ L) :
    ‖v j - u x‖ ≤ e + L * r := by
  have k1 := h.lip _ (h.zt_mem j) _ (closedBall_subset_closedBall h.Rn_le hx)
  rw [dist_comm] at hxj
  calc ‖v j - u x‖ ≤ ‖v j - u (zt j)‖ + ‖u (zt j) - u x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ e + L * r := by
        rw [norm_sub_rev]
        exact add_le_add (h.zv j) (k1.trans (mul_le_mul_of_nonneg_left hxj hL))

theorem le_sqrt_sq_add_sq_left (A B : ℝ) : A ≤ √(A ^ 2 + B ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg B])

theorem le_sqrt_sq_add_sq_right (A B : ℝ) : B ≤ √(A ^ 2 + B ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg A])

/-- **The net map** (metric part). -/
theorem exists_map (h : IsQSNet u T q zt a v D r L e e₂ W Rl Rn R) (hX : HasApproxSegments X)
    {Rg : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (he : 0 ≤ e) (he₂ : 0 ≤ e₂) (hR : 0 ≤ R) (hRg : 0 ≤ Rg)
    (hRn : R + (L * (e + L * r) + r) + L * (R + r) ≤ Rn)
    (hRng : 2 * Rg + (L * (e + L * r) + r) ≤ Rn) :
    ∃ (a₀ : X) (ha₀ : a₀ ∈ qsFibre a) (f : X → WithLp 2 ((EuclideanSpace ℝ (Fin k)) × qsFibre a)),
      dist a₀ q ≤ L * (e + L * r) + r ∧
      GHClose f q (WithLp.toLp 2 (0, ⟨a₀, ha₀⟩)) R (qsNetErr L e e₂ W r) ∧
      (∀ z ∈ closedBall q R, ‖(f z).fst - u z‖ ≤ qsNetErr L e e₂ W r) ∧
      HasMidpointsOn (closedBall (⟨a₀, ha₀⟩ : qsFibre a) Rg) (qsNetErr L e e₂ W r) := by
  classical
  set δ₀ := L * (e + L * r) + r with hδ₀
  have hδ₀0 : 0 ≤ δ₀ := by positivity
  have hRn0 : 0 ≤ Rn := by linarith
  have hq : q ∈ closedBall q Rn := mem_closedBall_self hRn0
  obtain ⟨j₁, -⟩ := h.cover q hq
  have hW : 0 ≤ W := (norm_nonneg _).trans (h.DW _ (h.vD j₁))
  set s := √(2 * e₂ + 8 * W * e) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : √(e₂ + 4 * W * e) ≤ s := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hW he])
  set idx := qsIdx zt r j₁ with hidxdef
  set f := qsMap zt a v r j₁ with hfdef
  have hidx : ∀ x ∈ closedBall q Rn, dist x (zt (idx x)) ≤ r := fun x hx =>
    dist_qsIdx_le zt j₁ (h.cover x hx)
  have hfd : ∀ x x', dist (f x) (f x') =
      √(dist (a (idx x)) (a (idx x')) ^ 2 + ‖v (idx x) - v (idx x')‖ ^ 2) := fun x x' =>
    dist_toLp_fibre _ _ _ _
  -- distortion on the net region
  have hdist : DistortionLE f (closedBall q Rn) (2 * r + s) := by
    intro x hx x' hx'
    rw [hfd]
    have k := h.abs_dist_net_sub_le (idx x) (idx x')
    have t1 := hidx x hx
    have t2 := hidx x' hx'
    have t3 := dist_triangle4 x (zt (idx x)) (zt (idx x')) x'
    have t4 := dist_triangle4 (zt (idx x)) x x' (zt (idx x'))
    rw [abs_le] at k ⊢
    constructor <;> linarith [dist_comm x (zt (idx x)), dist_comm x' (zt (idx x'))]
  -- the base point
  set j₀ := idx q with hj₀
  have hv0 : ‖v j₀‖ ≤ e + L * r := by
    have := h.norm_v_sub_le hq (hidx q hq) hL
    rwa [h.u_q, sub_zero] at this
  have ha₀ : dist (a j₀) q ≤ δ₀ := by
    have k1 := h.speed j₀ _ (h.vD j₀)
    rw [h.Ta] at k1
    calc dist (a j₀) q ≤ dist (a j₀) (zt j₀) + dist (zt j₀) q := dist_triangle _ _ _
      _ ≤ L * ‖v j₀‖ + r := by
          rw [dist_comm (a j₀), dist_comm (zt j₀) q]
          exact add_le_add k1 (hidx q hq)
      _ ≤ δ₀ := by rw [hδ₀]; gcongr
  have hbase : dist (f q) (WithLp.toLp 2 (0, ⟨a j₀, mem_qsFibre a j₀⟩)) ≤ e + L * r := by
    show dist (WithLp.toLp 2 (v j₀, (⟨a j₀, _⟩ : qsFibre a))) _ ≤ _
    rw [dist_toLp_fibre, dist_self, sub_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (norm_nonneg _)]
    exact hv0
  -- the map at fibre points
  have hfa : ∀ i, a i ∈ closedBall q Rn →
      dist (f (a i)) (WithLp.toLp 2 (0, ⟨a i, mem_qsFibre a i⟩)) ≤ 2 * e + (L + 1) * r + s := by
    intro i hi
    have hl := hidx (a i) hi
    show dist (WithLp.toLp 2 (v (idx (a i)), (⟨a (idx (a i)), _⟩ : qsFibre a))) _ ≤ _
    rw [dist_toLp_fibre, sub_zero]
    by_cases hli : idx (a i) = i
    · rw [hli] at hl ⊢
      rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
      have k1 := h.norm_v_sub_le hi hl hL
      have k2 := h.ua i
      calc ‖v i‖ ≤ ‖v i - u (a i)‖ + ‖u (a i)‖ := norm_le_norm_sub_add _ _
        _ ≤ 2 * e + (L + 1) * r + s := by nlinarith
    · have k := h.abs_dist_fibre_sub_le (Ne.symm hli)
      rw [dist_comm (a (idx (a i))) (a i)]
      rw [abs_le] at k
      nlinarith [dist_comm (a i) (zt (idx (a i)))]
  -- density with a margin
  set η := 2 * e + (L + 2) * r + s with hη
  set δ := η + (e + L * r) + (2 * r + s) with hδ
  have hηpos : 0 < η := by rw [hη]; nlinarith
  have hdens : ∀ y ∈ closedBall (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a j₀, mem_qsFibre a j₀⟩ :
      qsFibre a))) R, ∃ x ∈ closedBall q Rn, dist x q ≤ R + δ ∧ dist (f x) y ≤ η := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_eq_of_mem_qsFibre a y.snd.2
    have hy_eq : y = WithLp.toLp 2 (y.fst, (⟨a i, mem_qsFibre a i⟩ : qsFibre a)) := by
      rw [show (⟨a i, mem_qsFibre a i⟩ : qsFibre a) = y.snd from Subtype.ext hi]; rfl
    rw [hy_eq]
    rw [hy_eq, mem_closedBall, dist_toLp_fibre, sub_zero] at hy
    generalize y.fst = w at hy ⊢
    have hw : ‖w‖ ≤ R := (le_sqrt_sq_add_sq_right _ _).trans hy
    have hai : dist (a i) (a j₀) ≤ R := (le_sqrt_sq_add_sq_left _ _).trans hy
    obtain ⟨w', hw'D, hww'⟩ := h.Dnet w hw
    have hw'n : ‖w'‖ ≤ R + r := by
      have := norm_sub_norm_le w' w
      rw [norm_sub_rev] at this
      linarith
    have hxa := h.speed i w' hw'D
    have hxq : dist (T w' (a i)) q ≤ L * (R + r) + R + δ₀ := by
      have := dist_triangle4 (T w' (a i)) (a i) (a j₀) q
      nlinarith
    have hxR : T w' (a i) ∈ closedBall q Rn := by rw [mem_closedBall]; linarith
    have hl := hidx _ hxR
    -- the first step: `f x` is close to `(w', a i)`
    have hstep : dist (f (T w' (a i))) (WithLp.toLp 2 (w', (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
        ≤ 2 * e + L * r + r + s := by
      show dist (WithLp.toLp 2 (v (idx (T w' (a i))), (⟨a (idx (T w' (a i))), _⟩ : qsFibre a))) _
        ≤ _
      rw [dist_toLp_fibre]
      by_cases hli : idx (T w' (a i)) = i
      · rw [hli] at hl ⊢
        rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
        have k1 := h.norm_v_sub_le hxR hl hL
        have k2 := h.flowu i w' hw'D
        calc ‖v i - w'‖ ≤ ‖v i - u (T w' (a i))‖ + ‖u (T w' (a i)) - w'‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * e + L * r + r + s := by linarith
      · have k := h.abs_dist_sub_le hli hw'D
        rw [dist_comm (a (idx (T w' (a i)))) (a i)]
        rw [abs_le] at k
        linarith [dist_comm (T w' (a i)) (zt (idx (T w' (a i)))), mul_nonneg hL hr.le]
    have hstep2 : dist (WithLp.toLp 2 (w', (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
        (WithLp.toLp 2 (w, (⟨a i, mem_qsFibre a i⟩ : qsFibre a))) ≤ r := by
      rw [dist_toLp_fibre, dist_self, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
      exact hww'
    have hfx : dist (f (T w' (a i))) (WithLp.toLp 2 (w, (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
        ≤ η := by
      have := dist_triangle (f (T w' (a i)))
        (WithLp.toLp 2 (w', (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
        (WithLp.toLp 2 (w, (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
      rw [hη]; nlinarith
    refine ⟨T w' (a i), hxR, ?_, hfx⟩
    have k1 := hdist.dist_le hxR hq
    have k2 := dist_triangle4 (f (T w' (a i)))
      (WithLp.toLp 2 (w, (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a j₀, mem_qsFibre a j₀⟩ : qsFibre a))) (f q)
    have k3 : dist (WithLp.toLp 2 (w, (⟨a i, mem_qsFibre a i⟩ : qsFibre a)))
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a j₀, mem_qsFibre a j₀⟩ : qsFibre a))) ≤ R := by
      rw [dist_toLp_fibre, sub_zero]; exact hy
    have hb' := dist_comm (f q) (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)),
      (⟨a j₀, mem_qsFibre a j₀⟩ : qsFibre a)))
    rw [hδ]; linarith
  have hε : δ + 3 * η ≤ qsNetErr L e e₂ W r := by
    rw [hδ, hη, qsNetErr]; nlinarith
  refine ⟨a j₀, mem_qsFibre a j₀, f, ha₀, ?_, ?_, ?_⟩
  · refine ghClose_of_source_margin hX (closedBall_subset_closedBall (by nlinarith))
      (hbase.trans (by rw [qsNetErr]; nlinarith)) (hdist.mono subset_rfl (by rw [hη]; nlinarith))
      hdens hηpos hR (by rw [hδ]; positivity) hε
  · intro z hz
    have hz' : z ∈ closedBall q Rn := closedBall_subset_closedBall (by nlinarith) hz
    exact (h.norm_v_sub_le hz' (hidx z hz') hL).trans (by rw [qsNetErr]; nlinarith)
  · rintro ⟨y₁, hy₁⟩ h₁ ⟨y₂, hy₂⟩ h₂
    obtain ⟨i₁, rfl⟩ := exists_eq_of_mem_qsFibre a hy₁
    obtain ⟨i₂, rfl⟩ := exists_eq_of_mem_qsFibre a hy₂
    rw [mem_closedBall, Subtype.dist_eq] at h₁ h₂
    simp only [Subtype.dist_eq]
    set Dd := dist (a i₁) (a i₂) with hDd
    have hD2 : Dd ≤ 2 * Rg := by
      have := dist_triangle (a i₁) (a j₀) (a i₂)
      rw [dist_comm (a j₀)] at this; linarith
    obtain ⟨m, hm1, hm2⟩ := hX (a i₁) (a i₂) (Dd / 2) (by positivity)
      (by linarith [dist_nonneg (x := a i₁) (y := a i₂)]) r hr
    have hi₁ : a i₁ ∈ closedBall q Rn := by
      rw [mem_closedBall]; linarith [dist_triangle (a i₁) (a j₀) q]
    have hi₂ : a i₂ ∈ closedBall q Rn := by
      rw [mem_closedBall]; linarith [dist_triangle (a i₂) (a j₀) q]
    have hm : m ∈ closedBall q Rn := by
      rw [mem_closedBall]
      linarith [dist_triangle4 m (a i₁) (a j₀) q, dist_comm m (a i₁)]
    have k₁ := hfa i₁ hi₁
    have k₂ := hfa i₂ hi₂
    have d₁ := hdist.dist_map_le hi₁ hm
    have d₂ := hdist.dist_map_le hm hi₂
    have hεm : 2 * e + (L + 1) * r + s + (2 * r + s) + r ≤ qsNetErr L e e₂ W r := by
      rw [qsNetErr]; linarith [mul_nonneg hL hr.le]
    refine ⟨(f m).snd, ?_, ?_⟩
    · have := dist_snd_le_withLp_two
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a i₁, mem_qsFibre a i₁⟩ : qsFibre a))) (f m)
      simp only [WithLp.toLp_snd, Subtype.dist_eq] at this
      have t := dist_triangle (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a i₁, mem_qsFibre a i₁⟩ : qsFibre a)))
        (f (a i₁)) (f m)
      rw [dist_comm] at k₁
      linarith
    · have := dist_snd_le_withLp_two (f m)
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a i₂, mem_qsFibre a i₂⟩ : qsFibre a)))
      simp only [WithLp.toLp_snd, Subtype.dist_eq] at this
      have t := dist_triangle (f m) (f (a i₂))
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), (⟨a i₂, mem_qsFibre a i₂⟩ : qsFibre a)))
      linarith

end IsQSNet

end IntermediateCurvature
