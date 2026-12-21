module

public import RicciGeometry.Forms.CovariantMetric
public import RicciGeometry.Forms.AdjointSmooth

/-!
# Leibniz rule for `⟨η, ι_W ω⟩`

`mfderiv_formInner_interior`: for smooth forms `η` (degree `p`), `ω` (degree `p+1`) and a vector
field `W` differentiable at `x`,
`u ⟨η, ι_W ω⟩ = ⟨∇_u η, ι_W ω⟩ + ⟨η, ι_{∇_u W} ω⟩ + ⟨η, ι_W ∇_u ω⟩`.
The proof is the frame argument of `mfderiv_formInner`, with the `(p+1)`-form `ω` evaluated on the
fields `(W, F_s)`; the connection terms cancel by `frame_connection_terms_cancel`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter FiberBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace RicciGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M

open IntermediateCurvature (frameF dualFrame frameTriv)

local notation "emb" => Set.powersetCard.ofFinEmbEquiv.symm

/-- **Leibniz rule for `⟨η, ι_W ω⟩`.** -/
theorem mfderiv_formInner_interior {p : ℕ} {om : Form E M (p + 1)} {eta : Form E M p}
    (h : IsSmoothForm om) (h' : IsSmoothForm eta) (x : M) (u : TangentSpace 𝓘(ℝ, E) x)
    (W : Π z : M, TangentSpace 𝓘(ℝ, E) z) (hW : MDiffAt (T% W) x) :
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
        (fun z ↦ formInner (eta z) (interior (W z) (om z))) x u) =
      formInner (formCov eta x u) (interior (W x) (om x)) +
        formInner (eta x) (interior (cov W x u) (om x)) +
          formInner (eta x) (interior (W x) (formCov om x u)) := by
  classical
  have hxb : x ∈ (frameTriv E x).baseSet := IntermediateCurvature.mem_frameTriv_baseSet x
  set Dfld : Set.powersetCard (Fin (Module.finrank ℝ E)) p → Fin p →
      Π z : M, TangentSpace 𝓘(ℝ, E) z := fun s i ↦ dualFrame E x (emb s i) with hDfld
  set Ffld : Set.powersetCard (Fin (Module.finrank ℝ E)) p → Fin p →
      Π z : M, TangentSpace 𝓘(ℝ, E) z := fun s i ↦ frameF E x (emb s i) with hFfld
  set Gfld : Set.powersetCard (Fin (Module.finrank ℝ E)) p → Fin (p + 1) →
      Π z : M, TangentSpace 𝓘(ℝ, E) z := fun s ↦
        Fin.cons (α := fun _ : Fin (p + 1) ↦ Π z : M, TangentSpace 𝓘(ℝ, E) z) W (Ffld s)
    with hGfld
  have hDd : ∀ s i, MDiffAt (T% (Dfld s i)) x := fun s i ↦
    (IntermediateCurvature.contMDiffAt_dualFrame (k := 1) x _).mdifferentiableAt one_ne_zero
  have hFd : ∀ s i, MDiffAt (T% (Ffld s i)) x := fun s i ↦
    (IntermediateCurvature.contMDiffAt_frameF (k := 1) x _).mdifferentiableAt one_ne_zero
  have hGd : ∀ s i, MDiffAt (T% (Gfld s i)) x := fun s i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hW
    · exact hFd s j
  have hGz : ∀ s z, (fun i ↦ Gfld s i z) =
      Matrix.vecCons (W z) (fun i ↦ Ffld s i z) := fun s z ↦ by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · rfl
  set ps : Set.powersetCard (Fin (Module.finrank ℝ E)) p → M → ℝ :=
    fun s z ↦ eta z (fun i ↦ Dfld s i z) with hps
  set qs : Set.powersetCard (Fin (Module.finrank ℝ E)) p → M → ℝ :=
    fun s z ↦ om z (fun i ↦ Gfld s i z) with hqs
  have hpd : ∀ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x := fun s ↦
    mdifferentiableAt_apply_fields h' (Dfld s) (hDd s)
  have hqd : ∀ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x := fun s ↦
    mdifferentiableAt_apply_fields h (Gfld s) (hGd s)
  have hev : (fun z ↦ formInner (eta z) (interior (W z) (om z))) =ᶠ[𝓝 x]
      ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p, (ps s * qs s) := by
    filter_upwards [IntermediateCurvature.frameTriv_baseSet_mem_nhds (E := E) x] with z hz
    rw [Finset.sum_apply]
    refine (formInner_eq_sum_frame x hz (eta z) (interior (W z) (om z))).trans ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    show eta z (fun i ↦ Dfld s i z) * om z (Matrix.vecCons (W z) (fun i ↦ Ffld s i z)) = _
    rw [← hGz s z]
    rfl
  set dp : Set.powersetCard (Fin (Module.finrank ℝ E)) p → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
    fun s ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x with hdp
  set dq : Set.powersetCard (Fin (Module.finrank ℝ E)) p → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
    fun s ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x with hdq
  have hpH : ∀ s, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x (dp s) := fun s ↦ (hpd s).hasMFDerivAt
  have hqH : ∀ s, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x (dq s) := fun s ↦ (hqd s).hasMFDerivAt
  have hHas := HasMFDerivAt.sum (I := 𝓘(ℝ, E)) (z := x)
    (t := (Finset.univ : Finset (Set.powersetCard (Fin (Module.finrank ℝ E)) p)))
    (f := fun s ↦ ps s * qs s) fun s _ ↦ (hpH s).mul (hqH s)
  have hEq := (hHas.congr_of_eventuallyEq hev).mfderiv
  have hmf : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ)
        (fun z ↦ formInner (eta z) (interior (W z) (om z))) x u) =
      ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
        (ps s x * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x u) +
          qs s x * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x u)) := by
    dsimp only
    rw [hEq]
    refine (show _ = (∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (ps s x • dq s + qs s x • dp s)) u from rfl).trans ?_
    rw [sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ rfl
  have s2p : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (ps s) x u) =
        formCov eta x u (fun i ↦ Dfld s i x) +
          ∑ i : Fin p, eta x (Function.update (fun j ↦ Dfld s j x) i (cov (Dfld s i) x u)) :=
    fun s ↦ by
      have := formCov_apply_fields h' x u (Dfld s) (hDd s)
      linarith
  have s2q : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x u) =
        formCov om x u (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) +
          om x (Matrix.vecCons (cov W x u) (fun i ↦ Ffld s i x)) +
          ∑ i : Fin p, om x (Matrix.vecCons (W x)
            (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x u))) :=
    fun s ↦ by
      have this : formCov om x u (fun i ↦ Gfld s i x) =
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x u) -
            ∑ i : Fin (p + 1), om x (Function.update (fun j ↦ Gfld s j x) i
              (cov (Gfld s i) x u)) := formCov_apply_fields h x u (Gfld s) (hGd s)
      rw [hGz s x, Fin.sum_univ_succ] at this
      have e0 : (Function.update (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) 0 (cov (Gfld s 0) x u)) =
          Matrix.vecCons (cov W x u) (fun i ↦ Ffld s i x) := by
        exact Fin.update_cons_zero _ _ _
      have e1 : ∀ j : Fin p, (Function.update (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) j.succ
          (cov (Gfld s j.succ) x u)) = Matrix.vecCons (W x)
            (Function.update (fun j ↦ Ffld s j x) j (cov (Ffld s j) x u)) := fun j ↦
        (Fin.cons_update (α := fun _ : Fin (p + 1) ↦ TangentSpace 𝓘(ℝ, E) x) (W x)
          (fun i ↦ Ffld s i x) j (cov (Ffld s j) x u)).symm
      rw [e0] at this
      simp only [e1] at this
      have this2 : formCov om x u (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) =
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (qs s) x u) -
            (om x (Matrix.vecCons (cov W x u) (fun i ↦ Ffld s i x)) +
              ∑ i : Fin p, om x (Matrix.vecCons (W x)
                (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x u)))) := this
      rw [this2]
      ring
  have hc := frame_connection_terms_cancel x u (eta x) (interior (W x) (om x))
  rw [formInner_eq_sum_frame x hxb (formCov eta x u) (interior (W x) (om x)),
    formInner_eq_sum_frame x hxb (eta x) (interior (cov W x u) (om x)),
    formInner_eq_sum_frame x hxb (eta x) (interior (W x) (formCov om x u)), hmf]
  simp_rw [s2p, s2q]
  simp only [interior_apply] at hc ⊢
  have hsplit : ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      ps s x * (formCov om x u (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) +
          om x (Matrix.vecCons (cov W x u) (fun i ↦ Ffld s i x)) +
          ∑ i : Fin p, om x (Matrix.vecCons (W x)
            (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x u)))) +
        qs s x * (formCov eta x u (fun i ↦ Dfld s i x) +
          ∑ i : Fin p, eta x (Function.update (fun j ↦ Dfld s j x) i (cov (Dfld s i) x u))) =
      (formCov eta x u (fun i ↦ Dfld s i x) * om x (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) +
          eta x (fun i ↦ Dfld s i x) * om x (Matrix.vecCons (cov W x u) (fun i ↦ Ffld s i x)) +
          eta x (fun i ↦ Dfld s i x) *
            formCov om x u (Matrix.vecCons (W x) (fun i ↦ Ffld s i x))) +
        (eta x (fun i ↦ Dfld s i x) * ∑ i : Fin p, om x (Matrix.vecCons (W x)
              (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x u))) +
          om x (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) *
            ∑ i : Fin p, eta x (Function.update (fun j ↦ Dfld s j x) i
              (cov (Dfld s i) x u))) := fun s ↦ by
    show eta x (fun i ↦ Dfld s i x) * _ + om x (fun i ↦ Gfld s i x) * _ = _
    rw [hGz s x]
    ring
  rw [Finset.sum_congr rfl fun s _ ↦ hsplit s, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hc' : ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) p,
      (eta x (fun i ↦ Dfld s i x) * ∑ i : Fin p, om x (Matrix.vecCons (W x)
              (Function.update (fun j ↦ Ffld s j x) i (cov (Ffld s i) x u))) +
          om x (Matrix.vecCons (W x) (fun i ↦ Ffld s i x)) *
            ∑ i : Fin p, eta x (Function.update (fun j ↦ Dfld s j x) i
              (cov (Dfld s i) x u))) = 0 := hc
  rw [hc']
  ring

end RicciGeometry
