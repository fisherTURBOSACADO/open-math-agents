import OMAStatements.S_oeis_a340797

-- Problem: A340797: Integers whose number of divisors that are Brazilian sets a new record
-- Upstream: formal-conjectures statements/oeis-a340797.lean:0 (declaration OMA.S_oeis_a340797.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Direct proof, see the helper lemmas in the file.


namespace OMA.S_oeis_a340797


theorem b7 : Brazilian 7 := ⟨⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
theorem b13 : Brazilian 13 := ⟨⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

theorem nb_small (d : ℕ) (hd : d ≤ 6) : ¬ Brazilian d := by
  rintro ⟨⟨b, hb⟩, h2, h3, hp⟩
  simp only at h2 h3 hp
  interval_cases d <;> interval_cases b <;> first | omega | norm_num at hp

theorem brazil_mul (a c : ℕ) (ha : 2 ≤ a) (hc : a + 2 ≤ c) : Brazilian (a * c) := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  refine ⟨⟨b, by nlinarith⟩, by simp; omega, by simp; nlinarith, ?_⟩
  show (Nat.digits b (a * (b + 1))).Pairwise (· = ·)
  have h1 : a * (b + 1) = a + b * a := by ring
  have hmod : a * (b + 1) % b = a := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : a * (b + 1) / b = a := by
    rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  rw [Nat.digits_def' (by omega) (by positivity), hmod, hdiv, Nat.digits_of_lt b a (by omega) (by omega)]
  simp

theorem classify (d : ℕ) (hd : 2 ≤ d) (hnb : ¬ Brazilian d) :
    d.Prime ∨ (∃ p, p.Prime ∧ d = p * p) ∨ d = 6 := by
  have ha := Nat.minFac_prime (show d ≠ 1 by omega)
  obtain ⟨c, hc⟩ := Nat.minFac_dvd d
  have ha2 := ha.two_le
  rcases Nat.lt_or_ge c 2 with h | h
  · interval_cases c
    · simp at hc; omega
    · left; rw [hc]; simpa using ha
  · have hmc := Nat.minFac_prime (show c ≠ 1 by omega)
    have hmcd : c.minFac ∣ d := (Nat.minFac_dvd c).trans (Dvd.intro_left _ hc.symm)
    have hac : d.minFac ≤ c.minFac := Nat.minFac_le_of_dvd hmc.two_le hmcd
    have hcm : c.minFac ≤ c := Nat.minFac_le (by omega)
    rcases Nat.lt_or_ge (d.minFac + 1) c with h' | h'
    · exact absurd (by rw [hc]; exact brazil_mul _ c ha2 (by omega)) hnb
    · rcases Nat.lt_or_ge d.minFac c with h'' | h''
      · have hc1 : c = d.minFac + 1 := by omega
        rcases (show c.minFac = c ∨ c.minFac = d.minFac by omega) with e | e
        · have hcp : c.Prime := e ▸ hmc
          right; right
          rcases ha.eq_two_or_odd with h2 | h2
          · rw [hc, hc1, h2]
          · rcases hcp.eq_two_or_odd with h3 | h3 <;> omega
        · have : d.minFac ∣ c := e ▸ Nat.minFac_dvd c
          have h1 : d.minFac ∣ c - d.minFac := Nat.dvd_sub this (dvd_refl _)
          rw [show c - d.minFac = 1 by omega] at h1
          have := Nat.le_of_dvd one_pos h1
          omega
      · right; left
        have e : c = d.minFac := by omega
        rw [e] at hc
        exact ⟨d.minFac, ha, hc⟩

theorem tau_one : tau 1 = 1 := by simp [tau]

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau; rw [Nat.divisors_mul]; exact Finset.card_mul_le

theorem tau_prime {p : ℕ} (hp : p.Prime) : tau p = 2 := by
  rw [tau, Nat.Prime.divisors hp]; exact Finset.card_pair hp.one_lt.ne

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p ^ e) = e + 1 := by
  rw [tau, Nat.divisors_prime_pow hp]; simp

theorem tau_mul_cop {a b : ℕ} (h : Nat.Coprime a b) : tau (a * b) = tau a * tau b :=
  Nat.Coprime.card_divisors_mul h

def bnd : ℕ → ℕ → ℕ → ℕ
  | 0, _, R => R + 1
  | f+1, q, R => if q ≤ R then 2 * bnd f q (R / q) else 1

def tdiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, q, d => if q < d * d then true else if q % d = 0 then false else tdiv f q (d+1)

def isP (q : ℕ) : Bool := tdiv q q 2

def elp (g : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | f+1, R, q, Q, e, c, cur =>
    if Q ≤ R then g (R / Q) (c * (e+1)) (cur * Q) && elp g f R q (Q * q) (e+1) c cur else true

def go (leaf : ℕ → ℕ → Bool) (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, R, q, c, cur =>
    (decide (c < K) || leaf cur c) &&
    (decide (R < q) || decide (c * bnd 64 q R < K) ||
      ((!isP q || elp (fun R' c' cur' => go leaf K f R' (q+1) c' cur') 64 R q q 1 c cur) &&
        go leaf K f R (q+1) c cur))

theorem bnd_pos : ∀ f q R, 1 ≤ bnd f q R := by
  intro f
  induction f with
  | zero => intro q R; simp [bnd]
  | succ f ih =>
    intro q R; simp only [bnd]; split
    · have := ih q (R / q); omega
    · omega

theorem bnd_sound : ∀ f q R m, 2 ≤ q → 1 ≤ m → m ≤ R →
    (∀ p, p.Prime → p ∣ m → q ≤ p) → tau m ≤ bnd f q R := by
  intro f
  induction f with
  | zero =>
    intro q R m _ _ hR _
    have := Nat.card_divisors_le_self m
    simp only [bnd, tau] at *; omega
  | succ f ih =>
    intro q R m hq hm hR hP
    simp only [bnd]
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
      have hqp := hP _ hmf (Nat.minFac_dvd m)
      obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
      have hmle := Nat.minFac_le (show 0 < m by omega)
      generalize m.minFac = a at *
      have hm'pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · subst h; simp at hm'; omega
        · omega
      have hqR : q ≤ R := by omega
      rw [if_pos hqR]
      have h2 : m' ≤ R / q := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc m' * q ≤ m' * a := Nat.mul_le_mul_left _ hqp
          _ = m := by rw [hm']; ring
          _ ≤ R := hR
      have h3 := ih q (R / q) m' hq hm'pos h2 (fun p hp hpd => hP p hp (by
        rw [hm']; exact Dvd.dvd.mul_left hpd _))
      calc tau m = tau (a * m') := by rw [← hm']
        _ ≤ tau a * tau m' := tau_mul_le _ _
        _ = 2 * tau m' := by rw [tau_prime hmf]
        _ ≤ 2 * bnd f q (R / q) := by omega
    · have : m = 1 := by omega
      subst this
      rw [tau_one]
      split
      · have := bnd_pos f q (R / q); omega
      · omega

theorem tdiv_prime : ∀ f q d, 2 ≤ d → q.Prime → tdiv f q d = true := by
  intro f
  induction f with
  | zero => intro q d _ _; rfl
  | succ f ih =>
    intro q d hd hq
    simp only [tdiv]
    split
    · rfl
    · split
      · rename_i h1 h2
        have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero h2
        rcases hq.eq_one_or_self_of_dvd d hdq with h | h
        · omega
        · subst h; nlinarith
      · exact ih q (d+1) (by omega) hq

theorem isP_prime {q : ℕ} (hq : q.Prime) : isP q = true := tdiv_prime q q 2 le_rfl hq

theorem elp_sound (g : ℕ → ℕ → ℕ → Bool) (q c cur R : ℕ) (hq : 1 ≤ q) :
    ∀ f Q e, elp g f R q Q e c cur = true → Q = q ^ e → ∀ e', e ≤ e' → q ^ e' ≤ R →
      g (R / q ^ e') (c * (e' + 1)) (cur * q ^ e') = true := by
  intro f
  induction f with
  | zero => intro Q e h; simp [elp] at h
  | succ f ih =>
    intro Q e h hQ e' he' hR
    simp only [elp] at h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le he' with h1 | h1
      · subst h1; rw [← hQ]; exact h.1
      · exact ih (Q * q) (e + 1) h.2 (by rw [hQ, pow_succ]) e' (by omega) hR
    · rename_i hn
      have := Nat.pow_le_pow_right hq he'
      omega

theorem go_sound (leaf : ℕ → ℕ → Bool) (K : ℕ) : ∀ f R q c cur, 2 ≤ q →
    go leaf K f R q c cur = true →
    ∀ m, 1 ≤ m → m ≤ R → (∀ p, p.Prime → p ∣ m → q ≤ p) →
      c * tau m < K ∨ leaf (cur * m) (c * tau m) = true := by
  intro f
  induction f with
  | zero => intro R q c cur _ h; simp [go] at h
  | succ f ih =>
    intro R q c cur hq h m hm hR hP
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_or_ge 1 m with hm1 | hm1
    · have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
      have hqm : q ≤ m.minFac := hP _ hmf (Nat.minFac_dvd m)
      have hmle := Nat.minFac_le (show 0 < m by omega)
      rcases h2 with (hRq | hb) | ⟨hel, hgo⟩
      · omega
      · have := bnd_sound 64 q R m hq hm hR hP
        left
        calc c * tau m ≤ c * bnd 64 q R := Nat.mul_le_mul_left _ this
          _ < K := hb
      · by_cases hqd : q ∣ m
        · have hqprime : q.Prime := by
            rw [Nat.prime_def_minFac]
            refine ⟨hq, ?_⟩
            have e1 := Nat.minFac_le (show 0 < q by omega)
            have e2 := hP _ (Nat.minFac_prime (show q ≠ 1 by omega))
              ((Nat.minFac_dvd q).trans hqd)
            omega
          have hel' : elp (fun R' c' cur' => go leaf K f R' (q+1) c' cur') 64 R q q 1 c cur
              = true := by
            rcases hel with h | h
            · rw [isP_prime hqprime] at h; simp at h
            · exact h
          have hm0 : m ≠ 0 := by omega
          have hmr := Nat.ordProj_mul_ordCompl_eq_self m q
          have hcop := Nat.coprime_ordCompl hqprime hm0
          have hndvd := Nat.not_dvd_ordCompl hqprime hm0
          have hpos := Nat.ordCompl_pos q hm0
          have hle := Nat.ordProj_le q hm0
          have he := hqprime.factorization_pos_of_dvd hm0 hqd
          generalize m.factorization q = e at *
          generalize m / q ^ e = r at *
          have hQR : q ^ e ≤ R := hle.trans hR
          have hg := elp_sound _ q c cur R (by omega) 64 q 1 hel' (by simp) e he hQR
          have hrR : r ≤ R / q ^ e := by
            rw [Nat.le_div_iff_mul_le (by positivity)]
            rw [mul_comm, hmr]; exact hR
          have IH := ih (R / q ^ e) (q + 1) (c * (e + 1)) (cur * q ^ e) (by omega) hg r hpos hrR
            (fun p hp hpd => by
              have h1 := hP p hp (hpd.trans (Dvd.intro_left _ hmr))
              have h2 : p ≠ q := by rintro rfl; exact hndvd hpd
              omega)
          have htau : tau m = (e + 1) * tau r := by
            rw [← hmr, tau_mul_cop (Nat.Coprime.pow_left e hcop), tau_prime_pow hqprime]
          have k1 : c * tau m = c * (e + 1) * tau r := by rw [htau]; ring
          have k2 : cur * m = cur * q ^ e * r := by rw [← hmr]; ring
          rw [k1, k2]; exact IH
        · exact ih R (q + 1) c cur (by omega) hgo m hm hR (fun p hp hpd => by
            have h1 := hP p hp hpd
            have h2 : p ≠ q := by rintro rfl; exact hqd hpd
            omega)
    · have : m = 1 := by omega
      subst this
      simpa [tau_one] using h1


def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

def fp : List ℕ → List ℕ → ℕ
  | p :: ps, e :: es => p ^ e * fp ps es
  | _, _ => 1

def tp : List ℕ → List ℕ → ℕ
  | _ :: ps, e :: es => (e + 1) * tp ps es
  | _, _ => 1

theorem dvd_fp : ∀ (ps es : List ℕ), (∀ p ∈ ps, p.Prime) → ∀ q, q.Prime → q ∣ fp ps es → q ∈ ps := by
  intro ps
  induction ps with
  | nil => intro es _ q hq h; exact absurd (Nat.eq_one_of_dvd_one (by simpa [fp] using h)) hq.ne_one
  | cons p ps ih =>
    intro es hps q hq h
    cases es with
    | nil => exact absurd (Nat.eq_one_of_dvd_one (by simpa [fp] using h)) hq.ne_one
    | cons e es =>
      simp only [fp] at h
      rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hq (hps p (by simp))).mp (hq.dvd_of_dvd_pow h1)
        subst this; simp
      · exact List.mem_cons_of_mem _ (ih es (fun p hp => hps p (by simp [hp])) q hq h1)

theorem fp_pos : ∀ (ps es : List ℕ), (∀ p ∈ ps, p.Prime) → 0 < fp ps es := by
  intro ps
  induction ps with
  | nil => intro es _; simp [fp]
  | cons p ps ih =>
    intro es hps
    cases es with
    | nil => simp [fp]
    | cons e es =>
      simp only [fp]
      exact Nat.mul_pos (pow_pos (hps p (by simp)).pos _) (ih es (fun p hp => hps p (by simp [hp])))

theorem tau_fp : ∀ (ps es : List ℕ), (∀ p ∈ ps, p.Prime) → ps.Nodup → tau (fp ps es) = tp ps es := by
  intro ps
  induction ps with
  | nil => intro es _ _; simp [fp, tp, tau_one]
  | cons p ps ih =>
    intro es hps hnd
    cases es with
    | nil => simp [fp, tp, tau_one]
    | cons e es =>
      simp only [fp, tp]
      have hp := hps p (by simp)
      have hps' : ∀ p ∈ ps, p.Prime := fun p hp => hps p (by simp [hp])
      rw [List.nodup_cons] at hnd
      have hcop : Nat.Coprime (p ^ e) (fp ps es) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro h
        exact hnd.1 (dvd_fp ps es hps' p hp h)
      rw [tau_mul_cop hcop, tau_prime_pow hp, ih es hps' hnd.2]

theorem PL_prime : ∀ p ∈ PL, p.Prime := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem PL_nodup : PL.Nodup := by decide

def EE : Finset ℕ := {1, 6, 2, 3, 5, 11, 17, 19, 4, 9, 25, 49, 121, 169, 289, 361}

def ecount (h : ℕ) : ℕ := (EE.filter (fun d => d ∣ h)).card

theorem brazil_of_notE (d : ℕ) (hd0 : d ≠ 0) (hPL : ∀ q, q.Prime → q ∣ d → q ∈ PL)
    (hE : d ∉ EE) : Brazilian d := by
  by_contra hnb
  have hd1 : d ≠ 1 := by rintro rfl; exact hE (by decide)
  rcases classify d (by omega) hnb with hp | ⟨p, hp, rfl⟩ | rfl
  · have := hPL d hp dvd_rfl
    simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hnb b7 | exact hnb b13 | exact hE (by decide)
  · have := hPL p hp (dvd_mul_right p p)
    simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hE (by decide)
  · exact hE (by decide)

theorem bc_lower (h : ℕ) (h0 : h ≠ 0) (hPL : ∀ q, q.Prime → q ∣ h → q ∈ PL) :
    tau h - ecount h ≤ brazilCount h := by
  classical
  unfold brazilCount ecount tau
  calc h.divisors.card - (EE.filter (fun d => d ∣ h)).card
      ≤ (h.divisors \ EE.filter (fun d => d ∣ h)).card := Finset.le_card_sdiff _ _
    _ ≤ _ := by
      apply Finset.card_le_card
      intro d hd
      rw [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_filter] at hd
      obtain ⟨⟨hdh, _⟩, hnE⟩ := hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hdh, h0⟩, ?_⟩
      apply brazil_of_notE d (by rintro rfl; simp at hdh; exact h0 hdh)
        (fun q hq hqd => hPL q hq (hqd.trans hdh))
      exact fun h' => hnE ⟨h', hdh⟩

def sm (m : ℕ) : ℕ := ((Finset.range 7).filter (fun d => d ≠ 0 ∧ d ∣ m)).card

theorem bc_s (m : ℕ) (hm : m ≠ 0) : brazilCount m + sm m ≤ tau m := by
  classical
  unfold brazilCount sm tau
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro d hd
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hd
    rw [Nat.mem_divisors]
    rcases hd with h | h
    · exact (Nat.mem_divisors.mp h.1)
    · exact ⟨h.2.2, hm⟩
  · rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [Finset.mem_range] at h2
    exact nb_small d (by omega) h1.2

theorem bc_le_tau (m : ℕ) : brazilCount m ≤ tau m := by
  classical
  unfold brazilCount tau; exact Finset.card_filter_le _ _

theorem mem_pred {α : Type} : ∀ (l : List α) (a x : α), x ∈ a :: l →
    x = a ∨ ∃ w, (w, x) ∈ List.zip (a :: l) l := by
  intro l
  induction l with
  | nil => intro a x h; simp at h; left; exact h
  | cons b l ih =>
    intro a x h
    rw [List.mem_cons] at h
    rcases h with h | h
    · left; exact h
    · right
      rcases ih b x h with h' | ⟨w, hw⟩
      · subst h'; exact ⟨a, by simp⟩
      · exact ⟨w, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hw⟩

theorem between {α : Type} (f : α → ℕ) (n : ℕ) : ∀ (l : List α) (a : α), f a ≤ n →
    (∀ x ∈ a :: l, f x ≠ n) → (∃ z ∈ l, n ≤ f z) →
    ∃ x y, (x, y) ∈ List.zip (a :: l) l ∧ f x < n ∧ n < f y := by
  intro l
  induction l with
  | nil => intro a _ _ h; simp at h
  | cons b l ih =>
    intro a ha hne hz
    have hna := hne a (by simp)
    by_cases hb : n < f b
    · exact ⟨a, b, by simp, by omega, hb⟩
    · have hnb := hne b (by simp)
      obtain ⟨x, y, hxy, h1, h2⟩ := ih b (by omega) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (by
          obtain ⟨z, hz, hz'⟩ := hz
          rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · omega
          · exact ⟨z, hz, hz'⟩)
      exact ⟨x, y, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hxy, h1, h2⟩



def FLt : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0, 0, 0], [2, 1, 1, 0, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0, 0, 0], [3, 2, 1, 0, 0, 0, 0, 0], [4, 2, 1, 0, 0, 0, 0, 0], [3, 1, 1, 1, 0, 0, 0, 0], [2, 2, 1, 1, 0, 0, 0, 0], [4, 1, 1, 1, 0, 0, 0, 0], [3, 2, 1, 1, 0, 0, 0, 0], [4, 2, 1, 1, 0, 0, 0, 0], [3, 3, 1, 1, 0, 0, 0, 0], [5, 2, 1, 1, 0, 0, 0, 0], [4, 3, 1, 1, 0, 0, 0, 0], [6, 2, 1, 1, 0, 0, 0, 0], [4, 2, 2, 1, 0, 0, 0, 0], [3, 2, 1, 1, 1, 0, 0, 0], [4, 4, 1, 1, 0, 0, 0, 0], [5, 2, 2, 1, 0, 0, 0, 0], [4, 2, 1, 1, 1, 0, 0, 0], [3, 3, 1, 1, 1, 0, 0, 0], [5, 2, 1, 1, 1, 0, 0, 0], [4, 3, 1, 1, 1, 0, 0, 0], [6, 2, 1, 1, 1, 0, 0, 0], [4, 2, 2, 1, 1, 0, 0, 0], [5, 3, 1, 1, 1, 0, 0, 0], [4, 4, 1, 1, 1, 0, 0, 0], [5, 2, 2, 1, 1, 0, 0, 0], [6, 3, 1, 1, 1, 0, 0, 0], [4, 2, 1, 1, 1, 1, 0, 0], [3, 3, 1, 1, 1, 1, 0, 0], [5, 2, 1, 1, 1, 1, 0, 0], [4, 3, 1, 1, 1, 1, 0, 0], [6, 2, 1, 1, 1, 1, 0, 0], [4, 2, 2, 1, 1, 1, 0, 0], [5, 3, 1, 1, 1, 1, 0, 0], [4, 4, 1, 1, 1, 1, 0, 0], [5, 2, 2, 1, 1, 1, 0, 0], [6, 3, 1, 1, 1, 1, 0, 0], [4, 3, 2, 1, 1, 1, 0, 0], [6, 2, 2, 1, 1, 1, 0, 0], [7, 3, 1, 1, 1, 1, 0, 0], [5, 3, 2, 1, 1, 1, 0, 0], [4, 4, 2, 1, 1, 1, 0, 0], [4, 3, 1, 1, 1, 1, 1, 0], [6, 3, 2, 1, 1, 1, 0, 0], [4, 2, 2, 1, 1, 1, 1, 0], [5, 3, 1, 1, 1, 1, 1, 0], [4, 4, 1, 1, 1, 1, 1, 0], [5, 2, 2, 1, 1, 1, 1, 0], [6, 3, 1, 1, 1, 1, 1, 0], [4, 3, 2, 1, 1, 1, 1, 0], [6, 2, 2, 1, 1, 1, 1, 0], [7, 3, 1, 1, 1, 1, 1, 0], [5, 3, 2, 1, 1, 1, 1, 0], [4, 4, 2, 1, 1, 1, 1, 0], [4, 3, 1, 1, 1, 1, 1, 1], [6, 3, 2, 1, 1, 1, 1, 0], [5, 4, 2, 1, 1, 1, 1, 0], [5, 3, 1, 1, 1, 1, 1, 1], [4, 4, 1, 1, 1, 1, 1, 1]]
def FL : List (List ℕ) := [0, 0, 0, 0, 0, 0, 0, 0] :: FLt

def H : List ℕ := FL.map (fp PL)

def pairOK (a b : List ℕ) : Bool :=
  decide (tp PL a < tp PL b) && go (fun _ _ => false) (tp PL a + 1) 100000 (fp PL b - 1) 2 1 1

def leafB (L : ℕ) (cur c : ℕ) : Bool := decide (c < L + sm cur)

def brOK (es : List ℕ) : Bool :=
  decide (fp PL es < 240) ||
    go (leafB (tp PL es - ecount (fp PL es))) (tp PL es - ecount (fp PL es)) 100000
      (fp PL es - 1) 2 1 1

theorem pairs1 : ((List.zip FL FLt).take 34).all (fun x => pairOK x.1 x.2) = true := by
  decide +kernel

theorem pairs2 : ((List.zip FL FLt).drop 34).all (fun x => pairOK x.1 x.2) = true := by
  decide +kernel

theorem br1 : (FL.take 40).all brOK = true := by decide +kernel

theorem br2 : (FL.drop 40).all brOK = true := by decide +kernel

theorem pair_tau (a b : List ℕ) (hab : (a, b) ∈ List.zip FL FLt) :
    tau (fp PL a) < tau (fp PL b) ∧ ∀ m, 0 < m → m < fp PL b → tau m ≤ tau (fp PL a) := by
  have hall : (List.zip FL FLt).all (fun x => pairOK x.1 x.2) = true := by
    rw [← List.take_append_drop 34 (List.zip FL FLt), List.all_append, pairs1, pairs2]; rfl
  have hp := List.all_eq_true.mp hall _ hab
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [tau_fp PL a PL_prime PL_nodup, tau_fp PL b PL_prime PL_nodup]
  refine ⟨hp.1, fun m hm hlt => ?_⟩
  have := go_sound _ _ 100000 _ 2 1 1 le_rfl hp.2 m hm (by omega) (fun p hp _ => hp.two_le)
  simp at this
  omega

theorem fp0 : fp PL [0, 0, 0, 0, 0, 0, 0, 0] = 1 := by decide +kernel

theorem record_of_mem (b : List ℕ) (hb : b ∈ FL) : Record tau (fp PL b) := by
  rcases mem_pred FLt _ b hb with rfl | ⟨w, hw⟩
  · rw [fp0]; exact ⟨one_pos, fun m hm h1 => by omega⟩
  · obtain ⟨h1, h2⟩ := pair_tau w b hw
    exact ⟨fp_pos PL b PL_prime, fun m hm hlt => lt_of_le_of_lt (h2 m hm hlt) h1⟩

theorem record_of_H (n : ℕ) (hn : n ∈ H) : Record tau n := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  exact record_of_mem b hb

theorem notrec (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2095133040) (hr : Record tau n) : n ∈ H := by
  by_contra hn
  have hlast : fp PL [4, 4, 1, 1, 1, 1, 1, 1] = 2095133040 := by decide +kernel
  have hmem : [4, 4, 1, 1, 1, 1, 1, 1] ∈ FLt := by decide +kernel
  obtain ⟨x, y, hxy, hx, hy⟩ := between (fp PL) n FLt [0, 0, 0, 0, 0, 0, 0, 0] (by rw [fp0]; exact h1)
    (fun x hx heq => hn (List.mem_map.mpr ⟨x, hx, heq⟩)) ⟨_, hmem, by rw [hlast]; exact h2⟩
  obtain ⟨_, h4⟩ := pair_tau x y hxy
  have h5 := h4 n (by omega) hy
  have h6 := hr.2 (fp PL x) (fp_pos PL x PL_prime) hx
  omega

theorem rank_eq (X : ℕ) (hX : X ≤ 2095133040) :
    rank tau X = ((H.filter (fun x => decide (x ≤ X))).toFinset).card := by
  classical
  unfold rank
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hr⟩
    exact ⟨notrec n h1 (by omega) hr, h2⟩
  · rintro ⟨hH, h2⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hH
    exact ⟨⟨fp_pos PL b PL_prime, h2⟩, record_of_mem b hb⟩

theorem bc_record (n : ℕ) (h1 : 240 ≤ n) (h2 : n ≤ 2095133040) (hr : Record tau n) :
    Record brazilCount n := by
  have hH := notrec n (by omega) h2 hr
  obtain ⟨es, hes, rfl⟩ := List.mem_map.mp hH
  have hall : FL.all brOK = true := by
    rw [← List.take_append_drop 40 FL, List.all_append, br1, br2]; rfl
  have hb := List.all_eq_true.mp hall _ hes
  simp only [brOK, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · omega
  have hpos := fp_pos PL es PL_prime
  have hL : tp PL es - ecount (fp PL es) ≤ brazilCount (fp PL es) := by
    rw [← tau_fp PL es PL_prime PL_nodup]
    exact bc_lower _ hpos.ne' (fun q hq hqd => dvd_fp PL es PL_prime q hq hqd)
  refine ⟨hpos, fun m hm hlt => ?_⟩
  have := go_sound _ _ 100000 _ 2 1 1 le_rfl hb m hm (by omega) (fun p hp _ => hp.two_le)
  simp only [one_mul, leafB, decide_eq_true_eq] at this
  have h3 := bc_le_tau m
  have h4 := bc_s m (by omega)
  omega

theorem main_aux :
    Record tau 240 ∧ rank tau 240 = 12 ∧
    Record tau 2095133040 ∧ rank tau 2095133040 = 69 ∧
    ∀ n, 240 ≤ n → n ≤ 2095133040 → Record tau n → Record brazilCount n := by
  refine ⟨record_of_H 240 (by decide +kernel), ?_, record_of_H 2095133040 (by decide +kernel),
    ?_, bc_record⟩
  · rw [rank_eq 240 (by norm_num)]; decide +kernel
  · rw [rank_eq 2095133040 le_rfl]; decide +kernel


end OMA.S_oeis_a340797

theorem OMA.solution : type_of% @OMA.S_oeis_a340797.main := @OMA.S_oeis_a340797.main_aux
