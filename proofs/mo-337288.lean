import OMAStatements.S_mo_337288

-- Problem: A relaxed form of quantitative transversality
-- Upstream: formal-conjectures statements/mo-337288.lean:0 (declaration OMA.S_mo_337288.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)

open scoped ContDiff
open OMA.S_mo_337288

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i0 1
  let ℓ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp
      ((EuclideanSpace.proj i0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ))
  have hℓ : ∀ w, ℓ w = ((ℓ w).re : ℂ) := by
    intro w; simp [ℓ]
  have he0 : ℓ e0 = 1 := by simp [ℓ, e0]
  have hfC : ContDiffOn ℂ ⊤ f (Metric.ball 0 1) := hf.contDiffOn Metric.isOpen_ball.uniqueDiffOn
  have hfR : ContDiffOn ℝ 1 f (Metric.ball 0 1) := (hfC.restrict_scalars ℝ).of_le le_top
  have hcont : ContinuousOn (fun z => fderiv ℝ f z) (Metric.ball 0 1) :=
    hfR.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  let N : ℝ := (|M| + ε + 1) / δ
  have hN : δ * N = |M| + ε + 1 := by
    simp only [N]; field_simp
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun w => (δ : ℂ) * Complex.exp (Complex.I * ((N : ℂ) * ℓ w))
  have hnorm : ∀ w, ‖Complex.exp (Complex.I * ((N : ℂ) * ℓ w))‖ = 1 := by
    intro w
    rw [hℓ w, Complex.norm_exp]
    simp
  have hg : ∀ z, HasFDerivAt g ((δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
      (Complex.I • ((N : ℂ) • ℓ)))) z := by
    intro z
    exact (((ℓ.hasFDerivAt.const_mul (N : ℂ)).const_mul Complex.I).cexp).const_mul (δ : ℂ)
  refine ⟨g, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    simp only [g]
    fun_prop
  · intro z _
    simp only [g, norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, mul_one, le_refl]
  · intro z hz _
    have hzc : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      hsub (Metric.ball_subset_closedBall hz)
    have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hfR.differentiableOn one_ne_zero z hzc).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzc)).hasFDerivAt
    have hD : fderiv ℝ (fun w => f w + g w) z = _ := ((hfd.add (hg z))).fderiv
    dsimp only [gradNorm]
    rw [hD]
    have hfe : ‖fderiv ℝ f z e0‖ ≤ |M| := by
      calc ‖fderiv ℝ f z e0‖ ≤ ‖fderiv ℝ f z‖ * ‖e0‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f z‖ := by simp [e0]
        _ ≤ M := hM z (Metric.ball_subset_closedBall hz)
        _ ≤ |M| := le_abs_self M
    have hge : ‖((δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) e0‖ = |M| + ε + 1 := by
      simp only [ContinuousLinearMap.smul_apply, he0, smul_eq_mul, mul_one, norm_mul, hnorm,
        Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
      rw [abs_of_pos hδ, abs_of_pos (by positivity : (0:ℝ) < N)]
      linarith [hN]
    have key : ε < ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) e0‖ := by
      rw [ContinuousLinearMap.add_apply]
      have := norm_sub_norm_le (((δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) e0) (-(fderiv ℝ f z e0))
      rw [sub_neg_eq_add, norm_neg, add_comm] at this
      linarith
    refine lt_of_lt_of_le key ?_
    have h1 := Real.abs_le_sqrt (x := ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) e0‖)
      (y := ∑ j : Fin n, (‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) (EuclideanSpace.single j 1)‖ ^ 2 +
        ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) (Complex.I • EuclideanSpace.single j 1)‖ ^ 2)) ?_
    · rw [abs_of_nonneg (norm_nonneg _)] at h1
      exact h1
    · refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin n =>
        (‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) (EuclideanSpace.single j 1)‖ ^ 2 +
        ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) (Complex.I • EuclideanSpace.single j 1)‖ ^ 2))
        (fun j _ => by positivity) (Finset.mem_univ i0))
      simp only [e0]
      nlinarith [sq_nonneg ‖(fderiv ℝ f z + (δ : ℂ) • (Complex.exp (Complex.I * ((N : ℂ) * ℓ z)) •
        (Complex.I • ((N : ℂ) • ℓ)))) (Complex.I • EuclideanSpace.single i0 1)‖]

