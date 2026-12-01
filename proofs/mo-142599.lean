import OMAStatements.S_mo_142599

-- Problem: Epimorphisms between external tensor products
-- Upstream: formal-conjectures statements/mo-142599.lean:0 (declaration OMA.S_mo_142599.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: lift f over a diagonal of surjections from free modules, then use Good.diagonal and Good.cancel.

open scoped TensorProduct

namespace OMA.S_mo_142599

variable (k R S : Type) [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem tmul_smul_eq' (X : Pair k R S) (r : R) (s : S) (z : TProd k R S X) :
    (r ⊗ₜ[k] s : R ⊗[k] S) • z = leftAct k R S X r (rightAct k R S X s z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [leftAct, rightAct]
  | tmul a b =>
      letI : Module S (X.1.carrier ⊗[k] X.2.carrier) := rightMod k S X.1.carrier X.2.carrier
      letI : Module R (X.1.carrier ⊗[k] X.2.carrier) := TensorProduct.leftModule
      change (r • (s • (a ⊗ₜ[k] b))) = _
      simp only [leftAct, rightAct, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      have ht (s : S) (a : X.1.carrier) (b : X.2.carrier) : s • (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
        change (TensorProduct.comm k X.1.carrier X.2.carrier).symm
          (s • (TensorProduct.comm k X.1.carrier X.2.carrier) (a ⊗ₜ[k] b)) = _
        simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
      rw [ht, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem leftAct_tmul (X : Pair k R S) (r : R) (a : X.1.carrier) (b : X.2.carrier) :
    leftAct k R S X r (a ⊗ₜ[k] b) = (r • a) ⊗ₜ[k] b := by
  simp [leftAct, scalarMap]

theorem rightAct_tmul (X : Pair k R S) (s : S) (a : X.1.carrier) (b : X.2.carrier) :
    rightAct k R S X s (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
  simp [rightAct, scalarMap]

theorem leftAct_one (X : Pair k R S) (z : TProd k R S X) : leftAct k R S X 1 z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leftAct_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightAct_one (X : Pair k R S) (z : TProd k R S X) : rightAct k R S X 1 z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rightAct_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem leftAct_mul (X : Pair k R S) (r r' : R) (z : TProd k R S X) :
    leftAct k R S X (r * r') z = leftAct k R S X r (leftAct k R S X r' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leftAct_tmul, mul_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightAct_mul (X : Pair k R S) (s s' : S) (z : TProd k R S X) :
    rightAct k R S X (s * s') z = rightAct k R S X s (rightAct k R S X s' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rightAct_tmul, mul_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem left_right_comm (X : Pair k R S) (r : R) (s : S) (z : TProd k R S X) :
    leftAct k R S X r (rightAct k R S X s z) = rightAct k R S X s (leftAct k R S X r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rightAct_tmul, leftAct_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem leftAct_add (X : Pair k R S) (r r' : R) (z : TProd k R S X) :
    leftAct k R S X (r + r') z = leftAct k R S X r z + leftAct k R S X r' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leftAct_tmul, add_smul, TensorProduct.add_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem rightAct_add (X : Pair k R S) (s s' : S) (z : TProd k R S X) :
    rightAct k R S X (s + s') z = rightAct k R S X s z + rightAct k R S X s' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rightAct_tmul, add_smul, TensorProduct.tmul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem leftAct_smul (X : Pair k R S) (c : k) (r : R) (z : TProd k R S X) :
    leftAct k R S X (c • r) z = c • leftAct k R S X r z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leftAct_tmul, smul_assoc, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

theorem rightAct_smul (X : Pair k R S) (c : k) (s : S) (z : TProd k R S X) :
    rightAct k R S X (c • s) z = c • rightAct k R S X s z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rightAct_tmul, smul_assoc, TensorProduct.tmul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

theorem arrow_leftAct {X Y : Pair k R S} (f : Arrow k R S X Y) (r : R) (z : TProd k R S X) :
    f (leftAct k R S X r z) = leftAct k R S Y r (f z) := by
  have h := f.map_smul (r ⊗ₜ[k] (1 : S)) z
  rw [tmul_smul_eq', tmul_smul_eq', rightAct_one, rightAct_one] at h
  exact h

theorem arrow_rightAct {X Y : Pair k R S} (f : Arrow k R S X Y) (s : S) (z : TProd k R S X) :
    f (rightAct k R S X s z) = rightAct k R S Y s (f z) := by
  have h := f.map_smul ((1 : R) ⊗ₜ[k] s) z
  rw [tmul_smul_eq', tmul_smul_eq', leftAct_one, leftAct_one] at h
  exact h

def freeFP (T : Type) [CommRing T] [Algebra k T] (n : ℕ) : FP k T where
  carrier := Fin n → T
  addGroup := inferInstance
  rMod := inferInstance
  kMod := inferInstance
  scalarTower := inferInstance
  finitePresentation := inferInstance

theorem exists_lift {X Y : Pair k R S} (f : Arrow k R S X Y) (hf : Function.Surjective f)
    {n m : ℕ} (a : (Fin n → R) →ₗ[R] Y.1.carrier) (b : (Fin m → S) →ₗ[S] Y.2.carrier) :
    ∃ g : Arrow k R S (freeFP k R n, freeFP k S m) X,
      f.comp g = Arrow.diagonal (X := (freeFP k R n, freeFP k S m)) (Y := Y) a b := by
  let Z : Pair k R S := (freeFP k R n, freeFP k S m)
  choose x hx using fun (ij : Fin n × Fin m) =>
    hf (a (Pi.single ij.1 1) ⊗ₜ[k] b (Pi.single ij.2 1))
  let B : (Fin n → R) →ₗ[k] (Fin m → S) →ₗ[k] TProd k R S X :=
    LinearMap.mk₂ k (fun u v => ∑ i, ∑ j, leftAct k R S X (u i) (rightAct k R S X (v j) (x (i, j))))
      (by intro u u' v; simp [leftAct_add, Finset.sum_add_distrib])
      (by intro c u v; simp [leftAct_smul, Finset.smul_sum])
      (by intro u v v'; simp [rightAct_add, Finset.sum_add_distrib])
      (by intro c u v; simp [rightAct_smul, Finset.smul_sum])
  let G : TProd k R S Z →ₗ[k] TProd k R S X := TensorProduct.lift B
  have hG : ∀ (u : Fin n → R) (v : Fin m → S), G (u ⊗ₜ[k] v) =
      ∑ i, ∑ j, leftAct k R S X (u i) (rightAct k R S X (v j) (x (i, j))) := by
    intro u v; rfl
  have hl : ∀ r z, G (leftAct k R S Z r z) = leftAct k R S X r (G z) := by
    intro r z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        rw [leftAct_tmul]; erw [hG, hG]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact leftAct_mul k R S X r (u i) _
    | add x y hx hy => simp only [map_add, hx, hy]
  have hr : ∀ s z, G (rightAct k R S Z s z) = rightAct k R S X s (G z) := by
    intro s z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        rw [rightAct_tmul]; erw [hG, hG]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show leftAct k R S X (u i) (rightAct k R S X (s * v j) (x (i, j))) = _
        rw [rightAct_mul, left_right_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  letI : Module (R ⊗[k] S) (TProd k R S Z) := externalPairModule k R S Z
  let g : Arrow k R S Z X := mkArrow k R S G hl hr
  have hd : f.comp g = Arrow.diagonal (X := (freeFP k R n, freeFP k S m)) (Y := Y) a b := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        change f (G (u ⊗ₜ[k] v)) = TensorProduct.map (a.restrictScalars k) (b.restrictScalars k) (u ⊗ₜ[k] v)
        erw [hG, TensorProduct.map_tmul]
        simp only [map_sum, arrow_leftAct, arrow_rightAct, hx, rightAct_tmul, leftAct_tmul]
        conv_rhs => rw [← Finset.univ_sum_single u, ← Finset.univ_sum_single v]
        simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
          LinearMap.restrictScalars_apply, ← map_smul, Pi.single_smul', smul_eq_mul, mul_one]
        have hs : ∀ {T : Type} [CommRing T] {p : ℕ} (i : Fin p) (c : T),
            c • (Pi.single i 1 : Fin p → T) = Pi.single i c := by
          intro T _ p i c
          ext l
          simp [Pi.single_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hs, hs]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact ⟨g, hd⟩

theorem main_aux : ∀ {X Y : Pair k R S} (f : Arrow k R S X Y), Function.Surjective f →
    @Good k R S _ _ _ _ _ X Y f := by
  intro X Y f hf
  haveI h1 : Module.FinitePresentation R Y.1.carrier := Y.1.finitePresentation
  haveI h2 : Module.FinitePresentation S Y.2.carrier := Y.2.finitePresentation
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin' R Y.1.carrier
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin' S Y.2.carrier
  obtain ⟨g, hd⟩ := exists_lift k R S f hf a b
  have hsurj : Function.Surjective (Arrow.diagonal (X := (freeFP k R n, freeFP k S m)) (Y := Y) a b) := by
    change Function.Surjective (TensorProduct.map (a.restrictScalars k) (b.restrictScalars k))
    exact TensorProduct.map_surjective (g := a.restrictScalars k) (g' := b.restrictScalars k) ha hb
  have hgood := Good.diagonal (X := (freeFP k R n, freeFP k S m)) (Y := Y) a b hsurj
  rw [← hd] at hgood
  exact Good.cancel (X := X) (Y := Y) (Z := (freeFP k R n, freeFP k S m)) f g hgood


end OMA.S_mo_142599

theorem OMA.solution : type_of% @OMA.S_mo_142599.main := @OMA.S_mo_142599.main_aux
