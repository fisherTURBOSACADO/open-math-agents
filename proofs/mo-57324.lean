import OMAStatements.S_mo_57324

-- Problem: Involution on sextic polynomials?
-- Upstream: formal-conjectures statements/mo-57324.lean:0 (declaration OMA.S_mo_57324.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Direct proof, see the helper lemmas in the file.

open scoped BigOperators

namespace OMA.S_mo_57324


lemma hasValue_unique {F : Type u} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {x : I → AlgebraicClosure F} {z z' : AlgebraicClosure F}
    (h1 : hasValue n d x z) (h2 : hasValue n d x z') : z = z' := by
  obtain ⟨p, q, hpq, hq, hp⟩ := h1
  obtain ⟨p', q', hpq', hq', hp'⟩ := h2
  have key : p * q' = p' * q := by
    have h0 : (p * q' - p' * q) * d = 0 := by linear_combination (-q') * hpq + q * hpq'
    rcases mul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hd
  have e := congrArg (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x) key
  simp only [map_mul] at e
  rw [hp, hp'] at e
  have hqq := mul_ne_zero hq hq'
  apply mul_right_cancel₀ hqq
  linear_combination e

lemma hasValue_perm {F : Type u} [Field F] {n d : VarPoly F} (hd : d ≠ 0) {h : G}
    (hfix : fixesFraction n d h) {y : I → AlgebraicClosure F} {z : AlgebraicClosure F}
    (hv : hasValue n d (fun k => y (h k)) z) : hasValue n d y z := by
  obtain ⟨p, q, hpq, hq, hp⟩ := hv
  refine ⟨MvPolynomial.rename (fun i => h i) p, MvPolynomial.rename (fun i => h i) q, ?_, ?_, ?_⟩
  · have hR : MvPolynomial.rename (fun i => h i) d ≠ 0 := by
      intro h0
      apply hd
      apply MvPolynomial.rename_injective _ h.injective
      simpa using h0
    have e1 := congrArg (MvPolynomial.rename (fun i => h i)) hpq
    simp only [map_mul] at e1
    unfold fixesFraction at hfix
    apply mul_right_cancel₀ hR
    linear_combination d * e1 - MvPolynomial.rename (fun i => h i) q * hfix
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename] at hq ⊢
    exact hq
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename] at hp ⊢
    exact hp

theorem main_aux : ¬ ∃ (F : Type u) (hF : Field F), @hasInvolution F hF := by
  rintro ⟨F, hF, n, d, H, r, T, hd, hH, -, htrans, -, -, hT⟩
  let P : Polynomial F := Polynomial.X ^ 5 * (Polynomial.X - 1)
  have hPdeg : P.natDegree = 6 := by
    show (Polynomial.X ^ 5 * (Polynomial.X - 1) : Polynomial F).natDegree = 6
    compute_degree!
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at hPdeg
    simp at hPdeg
  have hPmap : P.map (algebraMap F (AlgebraicClosure F)) =
      Polynomial.X ^ 5 * (Polynomial.X - 1) := by
    simp [P]
  have hlc : P.leadingCoeff = 1 := by
    show (Polynomial.X ^ 5 * (Polynomial.X - 1) : Polynomial F).leadingCoeff = 1
    have hx : (Polynomial.X - 1 : Polynomial F) = Polynomial.X - Polynomial.C 1 := by simp
    rw [hx, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, Polynomial.leadingCoeff_X_sub_C]
    simp
  let a : I → AlgebraicClosure F := fun i => if i = 0 then 1 else 0
  have hPa : P.map (algebraMap F (AlgebraicClosure F)) =
      rootPoly (algebraMap F (AlgebraicClosure F) P.leadingCoeff) a := by
    rw [hPmap, hlc]
    simp [rootPoly, Fin.prod_univ_succ, a]
    ring
  obtain ⟨hTdeg, hTT, hroots⟩ := hT P hPdeg
  obtain ⟨b, hb, hTb⟩ := hroots a hPa
  have hbconst : ∀ i, b i = b 0 := by
    intro i
    obtain ⟨⟨h, hmem⟩, hh⟩ := htrans ((r 0).symm 0) ((r i).symm 0)
    have hfix := (hH h).1 hmem
    apply hasValue_unique hd (hb i)
    apply hasValue_perm hd hfix
    convert hb 0 using 2 with k
    simp only [a]
    have hiff : (r i (h k) = 0 ↔ r 0 k = 0) := by
      rw [Equiv.apply_eq_iff_eq_symm_apply, ← hh]
      show h k = h ((r 0).symm 0) ↔ r 0 k = 0
      rw [h.injective.eq_iff, Equiv.apply_eq_iff_eq_symm_apply]
    by_cases hk : r 0 k = 0
    · rw [if_pos (hiff.2 hk), if_pos hk]
    · rw [if_neg (fun e => hk (hiff.1 e)), if_neg hk]
  have hTb2 : (T P).map (algebraMap F (AlgebraicClosure F)) =
      rootPoly (algebraMap F (AlgebraicClosure F) (T P).leadingCoeff) (fun _ => b 0) := by
    rw [hTb]
    congr 1
    funext i
    exact hbconst i
  obtain ⟨-, -, hroots2⟩ := hT (T P) hTdeg
  obtain ⟨b', hb', hTb'⟩ := hroots2 (fun _ => b 0) hTb2
  have hb'c : ∀ i, b' i = b' 0 := fun i => hasValue_unique hd (hb' i) (hb' 0)
  rw [hTT, hPmap, hlc] at hTb'
  have hfun : b' = fun _ => b' 0 := funext hb'c
  rw [hfun] at hTb'
  simp only [rootPoly, map_one, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hTb'
  have e1 := congrArg (Polynomial.eval 1) hTb'
  have e0 := congrArg (Polynomial.eval 0) hTb'
  simp at e1 e0
  have hw : b' 0 = 1 := by
    have := pow_eq_zero_iff (n := 6) (by norm_num) |>.mp e1.symm
    linear_combination -this
  rw [hw] at e0
  norm_num at e0


end OMA.S_mo_57324

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := @OMA.S_mo_57324.main_aux
