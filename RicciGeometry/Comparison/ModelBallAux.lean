module

public import RicciGeometry.Cone.PolarPerimeter

/-!
# Frame-to-bilinear step for the model ball (Bishop–Gromov rigidity, R4a)

If the Gram matrix `Ĝ(t) = (g(D exp_p(tθ) w_i, D exp_p(tθ) w_j))` equals `c · 1` on every
`g_p`-orthonormal frame `w` of `θ^⊥`, then `g(D exp_p(tθ) x, D exp_p(tθ) y) = c · g_p(x, y)` for all
`x, y ∈ θ^⊥` (extension of one unit vector to a frame, then polarization).
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace RicciGeometry

open IntermediateCurvature

section TInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (q : M)

/-- Inner product of `T_qM`, on vectors written as elements of `E`. -/
abbrev tinner (a b : E) : ℝ := @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ a b

theorem tinner_add_left (a b c : E) :
    tinner q (a + b) c = tinner q a c + tinner q b c :=
  @inner_add_left ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem tinner_add_right (a b c : E) :
    tinner q a (b + c) = tinner q a b + tinner q a c :=
  @inner_add_right ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem tinner_sub_left (a b c : E) :
    tinner q (a - b) c = tinner q a c - tinner q b c :=
  @inner_sub_left ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem tinner_sub_right (a b c : E) :
    tinner q a (b - c) = tinner q a b - tinner q a c :=
  @inner_sub_right ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem tinner_smul_left (r : ℝ) (a b : E) : tinner q (r • a) b = r * tinner q a b :=
  @real_inner_smul_left (TangentSpace 𝓘(ℝ, E) q) _ _ a b r
theorem tinner_smul_right (r : ℝ) (a b : E) : tinner q a (r • b) = r * tinner q a b :=
  @real_inner_smul_right (TangentSpace 𝓘(ℝ, E) q) _ _ a b r
theorem tinner_comm (a b : E) : tinner q a b = tinner q b a :=
  @real_inner_comm (TangentSpace 𝓘(ℝ, E) q) _ _ b a
theorem tinner_self (a : E) : tinner q a a = @norm (TangentSpace 𝓘(ℝ, E) q) _ a ^ 2 :=
  @real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ, E) q) _ _ a
theorem tinner_zero_left (a : E) : tinner q 0 a = 0 :=
  @inner_zero_left ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a

/-- Inner product of `T_qM`, on vectors written as elements of `T_qM`. -/
abbrev qinner (a b : TangentSpace 𝓘(ℝ, E) q) : ℝ := @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ a b

theorem qinner_add_left (a b c : TangentSpace 𝓘(ℝ, E) q) :
    qinner q (a + b) c = qinner q a c + qinner q b c :=
  @inner_add_left ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem qinner_add_right (a b c : TangentSpace 𝓘(ℝ, E) q) :
    qinner q a (b + c) = qinner q a b + qinner q a c :=
  @inner_add_right ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem qinner_sub_left (a b c : TangentSpace 𝓘(ℝ, E) q) :
    qinner q (a - b) c = qinner q a c - qinner q b c :=
  @inner_sub_left ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem qinner_sub_right (a b c : TangentSpace 𝓘(ℝ, E) q) :
    qinner q a (b - c) = qinner q a b - qinner q a c :=
  @inner_sub_right ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a b c
theorem qinner_smul_left (r : ℝ) (a b : TangentSpace 𝓘(ℝ, E) q) :
    qinner q (r • a) b = r * qinner q a b :=
  @real_inner_smul_left (TangentSpace 𝓘(ℝ, E) q) _ _ a b r
theorem qinner_smul_right (r : ℝ) (a b : TangentSpace 𝓘(ℝ, E) q) :
    qinner q a (r • b) = r * qinner q a b :=
  @real_inner_smul_right (TangentSpace 𝓘(ℝ, E) q) _ _ a b r
theorem qinner_comm (a b : TangentSpace 𝓘(ℝ, E) q) : qinner q a b = qinner q b a :=
  @real_inner_comm (TangentSpace 𝓘(ℝ, E) q) _ _ b a
theorem qinner_zero_left (a : TangentSpace 𝓘(ℝ, E) q) : qinner q 0 a = 0 :=
  @inner_zero_left ℝ (TangentSpace 𝓘(ℝ, E) q) _ _ _ a

end TInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M]



omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
/-- A unit vector of `θ^⊥` extends to a `g_p`-orthonormal frame `w` of `θ^⊥` with `w 0 = x`
(`dim E = m + 1`, `m ≥ 1`). -/
theorem exists_frame_first {m : ℕ} (hdim : Module.finrank ℝ E = m + 2) {p : M} {θ x : E}
    (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1)
    (hx : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ x x = 1)
    (hθx : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ x = 0) :
    ∃ w : Fin (m + 1) → E,
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0) ∧
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) ∧ w 0 = x := by
  have hdim' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) p) = Fintype.card (Fin (m + 2)) := by
    rw [Fintype.card_fin]; exact hdim
  let v : Fin (m + 2) → TangentSpace 𝓘(ℝ, E) p := fun i ↦
    if i = 0 then (θ : TangentSpace 𝓘(ℝ, E) p) else if i = 1 then (x : TangentSpace 𝓘(ℝ, E) p)
      else 0
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin (m + 2))).restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have h10 : (1 : Fin (m + 2)) ≠ 0 := Fin.zero_lt_one.ne'
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.restrict, v, h10, h10.symm, hθ, hx, hθx, show tinner p x θ = 0 from (tinner_comm p x θ).trans hθx]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hdim'
  have hb0 : b 0 = θ := by simpa [v] using hb 0 (by simp)
  have hb1 : b 1 = x := by
    simpa [v, (Fin.zero_lt_one.ne' : (1 : Fin (m + 2)) ≠ 0)] using hb 1 (by simp)
  refine ⟨fun i ↦ b i.succ, ?_, ?_, ?_⟩
  · intro i j
    have := orthonormal_iff_ite.mp b.orthonormal i.succ j.succ
    simpa [Fin.succ_inj] using this
  · intro i
    have := orthonormal_iff_ite.mp b.orthonormal 0 i.succ
    rw [hb0] at this
    simpa [(Fin.succ_ne_zero i).symm] using this
  · show b (0 : Fin (m + 1)).succ = x
    rw [Fin.succ_zero_eq_one]; exact hb1

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [T2Space M] in
/-- **Frames to bilinear forms.** If `Ĝ(t) = c · 1` for every orthonormal frame of `θ^⊥`, then
`g(D exp_p(tθ) x, D exp_p(tθ) y) = c g_p(x, y)` for all `x, y ∈ θ^⊥`. -/
theorem jacobiGramUnitEntry_eq_of_frames {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {p : M}
    {θ : E} (hθ : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ θ = 1) {t c : ℝ}
    (hframe : ∀ w : Fin m → E,
      (∀ i j, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ (w i) (w j) = if i = j then 1 else 0) →
      (∀ i, @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ (w i) = 0) →
      jacobiGramUnit (E := E) p θ w t = c • (1 : Matrix (Fin m) (Fin m) ℝ))
    {x y : E} (hx : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ x = 0)
    (hy : @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ θ y = 0) :
    jacobiGramUnitEntry (E := E) p θ x y t =
      c * @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ x y := by
  set B : E → E → ℝ := fun a b ↦ jacobiGramUnitEntry (E := E) p θ a b t with hB
  have hBe : ∀ a b, B a b = qinner (expMap (E := E) p (t • θ : E))
      (dExp (E := E) p (t • θ : E) a) (dExp (E := E) p (t • θ : E) b) := fun a b ↦ rfl
  have hBsymm : ∀ a b, B a b = B b a := fun a b ↦ by
    rw [hBe, hBe]; exact qinner_comm _ _ _
  have hBLadd : ∀ a b c, B (a + b) c = B a c + B b c := fun a b c ↦ by
    have e : dExp (E := E) p (t • θ : E) (a + b) =
        dExp (E := E) p (t • θ : E) a + dExp (E := E) p (t • θ : E) b := map_add _ _ _
    rw [hBe, hBe, hBe, e, qinner_add_left]
  have hBRadd : ∀ a b c, B a (b + c) = B a b + B a c := fun a b c ↦ by
    rw [hBsymm, hBLadd, hBsymm b a, hBsymm c a]
  have hBLsub : ∀ a b c, B (a - b) c = B a c - B b c := fun a b c ↦ by
    have e : dExp (E := E) p (t • θ : E) (a - b) =
        dExp (E := E) p (t • θ : E) a - dExp (E := E) p (t • θ : E) b := map_sub _ _ _
    rw [hBe, hBe, hBe, e, qinner_sub_left]
  have hBRsub : ∀ a b c, B a (b - c) = B a b - B a c := fun a b c ↦ by
    rw [hBsymm, hBLsub, hBsymm b a, hBsymm c a]
  have hBLsmul : ∀ (r : ℝ) a c, B (r • a) c = r * B a c := fun r a c ↦ by
    have e : dExp (E := E) p (t • θ : E) (r • a) = r • dExp (E := E) p (t • θ : E) a :=
      map_smul _ _ _
    rw [hBe, hBe, e, qinner_smul_left]
  have hBRsmul : ∀ (r : ℝ) a c, B a (r • c) = r * B a c := fun r a c ↦ by
    rw [hBsymm, hBLsmul, hBsymm c a]
  have hB0 : ∀ a, B 0 a = 0 := fun a ↦ by
    have e : dExp (E := E) p (t • θ : E) (0 : E) = 0 := map_zero _
    rw [hBe, e, qinner_zero_left]
  have hθt : tinner p θ θ = 1 := hθ
  have hQ : ∀ a : E, tinner p θ a = 0 → B a a = c * tinner p a a := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      rw [hB0, tinner_zero_left]; ring
    have hr : 0 < @norm (TangentSpace 𝓘(ℝ, E) p) _ a := by
      rcases (@norm_nonneg (TangentSpace 𝓘(ℝ, E) p) _ a).lt_or_eq with h | h
      · exact h
      · exact absurd ((@norm_eq_zero (TangentSpace 𝓘(ℝ, E) p) _ a).mp h.symm) ha0
    set r := @norm (TangentSpace 𝓘(ℝ, E) p) _ a with hrdef
    have hm : m ≠ 0 := by
      rintro rfl
      have hdim1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) p) = 1 := hdim
      have hθ0 : θ ≠ 0 := fun h ↦ by
        rw [h, tinner_zero_left] at hθt; exact zero_ne_one hθt
      obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' (θ : TangentSpace 𝓘(ℝ, E) p)
        (by exact hθ0)).mp hdim1 (a : TangentSpace 𝓘(ℝ, E) p)
      have hs' : s • θ = a := hs
      have : s = 0 := by
        have h2 : tinner p θ (s • θ) = 0 := by rw [hs']; exact ha
        rw [tinner_smul_right, hθt, mul_one] at h2
        exact h2
      apply ha0
      rw [← hs', this, zero_smul]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    set u : E := r⁻¹ • a with hu
    have hu1 : tinner p u u = 1 := by
      rw [hu, tinner_smul_left, tinner_smul_right, tinner_self, ← hrdef]
      field_simp
    have huθ : tinner p θ u = 0 := by
      rw [hu, tinner_smul_right, ha, mul_zero]
    obtain ⟨w, hw, hwθ, hw0⟩ := exists_frame_first (m := m') hdim hθ hu1 huθ
    have h1 := congrFun (congrFun (hframe w hw hwθ) 0) 0
    have h2 : B u u = c := by
      have : jacobiGramUnitEntry (E := E) p θ (w 0) (w 0) t = c := by
        simpa [jacobiGramUnit] using h1
      rwa [hw0] at this
    have hau : a = r • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hau, hBLsmul, hBRsmul, h2, tinner_smul_left, tinner_smul_right, hu1]
    ring
  have hx' : tinner p θ x = 0 := hx
  have hy' : tinner p θ y = 0 := hy
  have hxy := hQ (x + y) (by rw [tinner_add_right, hx', hy', add_zero])
  have hxmy := hQ (x - y) (by rw [tinner_sub_right, hx', hy', sub_zero])
  have hxx := hQ x hx'
  have hyy := hQ y hy'
  rw [hBLadd, hBRadd, hBRadd, hBsymm y x, hxx, hyy] at hxy
  rw [hBLsub, hBRsub, hBRsub, hBsymm y x, hxx, hyy] at hxmy
  rw [tinner_add_left, tinner_add_right, tinner_add_right, tinner_comm p y x] at hxy
  rw [tinner_sub_left, tinner_sub_right, tinner_sub_right, tinner_comm p y x] at hxmy
  show B x y = c * tinner p x y
  linarith

end RicciGeometry
