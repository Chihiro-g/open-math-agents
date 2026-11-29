import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R3.H2.R1
-- Credit: @Chihiro-g

namespace Erdos1052Saturated

open Finset Function Relation

private lemma odd_dvd_of_odd {a p : ℕ} (ha : Odd a) (hp : p ∣ a) : Odd p := by
  obtain ⟨k, hk⟩ := hp
  exact (Nat.odd_mul.mp (hk ▸ ha)).1

private lemma mod_two_mul_eq_of_odd_dvd {a d : ℕ} (ha : Odd a) (hd : d ∣ a) :
    a % (2 * d) = d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp ha).2
  obtain ⟨m, rfl⟩ := hk
  have h1 : d * (2 * m + 1) = (2 * d) * m + d := by ring
  rw [h1, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := (Nat.odd_mul.mp ha).1.pos; omega)

private lemma list_length_eq_count_three_add_mod2 (L : List ℕ)
    (h : ∀ p ∈ L, p = 3 ∨ p % 3 = 2) :
    L.length = L.count 3 + (L.filter (fun p => p % 3 = 2)).length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    have hL := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases hp with rfl | hm
    · simp [hL]; omega
    · have hne : p ≠ 3 := by omega
      simp [hne, hm, hL]; omega

private lemma exists_large_prime_factor {a : ℕ} (hOdd : Odd a)
    (hSieve : ∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2 * d) ≠ d)
    (hCount : padicValNat 3 a + (a.primeFactorsList.filter (fun p => p % 3 = 2)).length = 4)
    (hNoOne : ∀ p : ℕ, p.Prime → p ∣ a → p % 3 ≠ 1) :
    a.primeFactorsList.length = 4 ∧
      ∃ p ∈ a.primeFactorsList, 269 ≤ p ∧ p % 3 = 2 := by
  have ha0 : a ≠ 0 := hOdd.pos.ne'
  have hmem_trich : ∀ p ∈ a.primeFactorsList, p = 3 ∨ p % 3 = 2 := by
    intro p hp
    obtain ⟨hP, hDvd⟩ := (Nat.mem_primeFactorsList ha0).mp hp
    have hne1 := hNoOne p hP hDvd
    by_cases h0 : p % 3 = 0
    · left
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp h3p).symm
    · right; omega
  have hlen : a.primeFactorsList.length = 4 := by
    rw [list_length_eq_count_three_add_mod2 _ hmem_trich,
      Nat.primeFactorsList_count_eq, Nat.factorization_def _ Nat.prime_three]
    exact hCount
  refine ⟨hlen, ?_⟩
  by_contra! hAll
  have hsmall : ∀ p ∈ a.primeFactorsList, p = 3 ∨ p = 5 ∨ p = 11 := by
    intro p hp
    obtain ⟨hP, hDvd⟩ := (Nat.mem_primeFactorsList ha0).mp hp
    rcases hmem_trich p hp with rfl | hm
    · exact Or.inl rfl
    · have hlt : p < 269 := by
        by_contra! hge
        exact hAll p hp hge hm
      have hpos : 1 ≤ p := hP.pos
      have hpOdd : p % 2 = 1 := Nat.odd_iff.mp (odd_dvd_of_odd hOdd hDvd)
      have hin : p ∈ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
        by_contra hnot
        exact hSieve p hpos (by omega) hnot (mod_two_mul_eq_of_odd_dvd hOdd hDvd)
      simp only [mem_insert, mem_singleton] at hin
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hndvd (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 400)
      (hnot : d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ)) : ¬ d ∣ a :=
    fun hd => hSieve d hd1 hd2 hnot (mod_two_mul_eq_of_odd_dvd hOdd hd)
  have h15 : ¬ 15 ∣ a := hndvd 15 (by decide) (by decide) (by decide)
  have h25 : ¬ 25 ∣ a := hndvd 25 (by decide) (by decide) (by decide)
  have h27 : ¬ 27 ∣ a := hndvd 27 (by decide) (by decide) (by decide)
  have h33 : ¬ 33 ∣ a := hndvd 33 (by decide) (by decide) (by decide)
  have h55 : ¬ 55 ∣ a := hndvd 55 (by decide) (by decide) (by decide)
  have h121 : ¬ 121 ∣ a := hndvd 121 (by decide) (by decide) (by decide)
  obtain ⟨x1, x2, x3, x4, hlist⟩ :
      ∃ x1 x2 x3 x4, a.primeFactorsList = [x1, x2, x3, x4] := by
    match h : a.primeFactorsList with
    | [x1, x2, x3, x4] => exact ⟨x1, x2, x3, x4, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _::_::_::_::_::_ => simp [h] at hlen
  have hprod : x1 * x2 * x3 * x4 = a := by
    have := Nat.prod_primeFactorsList ha0
    rw [hlist] at this
    simpa [mul_assoc] using this
  have hx1 : x1 = 3 ∨ x1 = 5 ∨ x1 = 11 := hsmall x1 (by simp [hlist])
  have hx2 : x2 = 3 ∨ x2 = 5 ∨ x2 = 11 := hsmall x2 (by simp [hlist])
  have hx3 : x3 = 3 ∨ x3 = 5 ∨ x3 = 11 := hsmall x3 (by simp [hlist])
  have hpair {u v : ℕ} (hu : u = 3 ∨ u = 5 ∨ u = 11) (hv : v = 3 ∨ v = 5 ∨ v = 11)
      (hd : u * v ∣ a) : u = 3 ∧ v = 3 := by
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact (h15 hd).elim
    · exact (h33 hd).elim
    · exact (h15 hd).elim
    · exact (h25 hd).elim
    · exact (h55 hd).elim
    · exact (h33 hd).elim
    · exact (h55 hd).elim
    · exact (h121 hd).elim
  have h12 : x1 * x2 ∣ a := ⟨x3 * x4, by rw [← hprod]; ring⟩
  have h13 : x1 * x3 ∣ a := ⟨x2 * x4, by rw [← hprod]; ring⟩
  have ⟨e1, e2⟩ := hpair hx1 hx2 h12
  have ⟨_, e3⟩ := hpair hx1 hx3 h13
  apply h27
  exact ⟨x4, by rw [← hprod, e1, e2, e3]⟩

private lemma prime_dvd_two_pow_add_one_ge {p q : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hq : q.Prime) (hq3 : 3 < q) (hdvd : q ∣ 2 ^ p + 1) : 2 * p + 1 ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hq2
    omega
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne
  have hup : (u : ZMod q) ^ p = -1 := by
    have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hz
    change (2 : ZMod q) ^ p = -1
    linear_combination hz
  have hu2p : u ^ (2 * p) = 1 := by
    apply Units.ext
    push_cast
    rw [mul_comm, pow_mul, hup]
    norm_num
  have ho_dvd : orderOf u ∣ 2 * p := orderOf_dvd_of_pow_eq_one hu2p
  have ho_ndvd_p : ¬ orderOf u ∣ p := by
    intro hd
    have h1 : u ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have h1' : (u : ZMod q) ^ p = 1 := by simpa using congrArg Units.val h1
    rw [hup] at h1'
    have : (2 : ZMod q) = 0 := by linear_combination -h1'
    exact h2ne this
  have ho_ne_2 : orderOf u ≠ 2 := by
    intro h2
    have h1 : u ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one u
    have h1' : (2 : ZMod q) ^ 2 = 1 := by simpa [u] using congrArg Units.val h1
    have h3z : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h1'
    have hq3' : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
    have := Nat.le_of_dvd (by decide : 0 < 3) hq3'
    omega
  have hpne2 : p ≠ 2 := by
    rintro rfl
    exact absurd hpOdd (by decide)
  have h2dvd : 2 ∣ orderOf u := by
    by_contra hnot
    have hcop : Nat.Coprime (orderOf u) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot |>.symm
    exact ho_ndvd_p (hcop.dvd_of_dvd_mul_left ho_dvd)
  obtain ⟨m, hm⟩ := h2dvd
  have hmp : m ∣ p := by
    rw [hm] at ho_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp ho_dvd
  have hmeq : m = p := by
    rcases hp.eq_one_or_self_of_dvd m hmp with rfl | rfl
    · exfalso; exact ho_ne_2 (by omega)
    · rfl
  have ho_eq : orderOf u = 2 * p := by rw [hm, hmeq]
  have hcard : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [ho_eq, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hcard
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hcard
  omega

private lemma chain_prod_bound (V L : Finset ℕ) (ch : ℕ → ℕ)
    (hLV : L ⊆ V) (hge : ∀ p ∈ V, 3 ≤ p)
    (hmap : ∀ p ∈ V \ L, ch p ∈ V ∧ 2 * ch p ≤ p + 1)
    (hinj : ∀ x ∈ V \ L, ∀ y ∈ V \ L, ch x = ch y → x = y) :
    (∏ p ∈ V, (p + 1)) * (∏ r ∈ L, (r - 1)) ≤
      (∏ p ∈ V, p) * (∏ r ∈ L, (r + 1)) := by
  classical
  have hpos1 : 0 < ∏ p ∈ V \ L, (p - 1) :=
    prod_pos fun p hp => by have := hge p (sdiff_subset hp); omega
  apply Nat.le_of_mul_le_mul_right _ hpos1
  have hL : (∏ p ∈ V, (p + 1)) * (∏ r ∈ L, (r - 1)) * (∏ p ∈ V \ L, (p - 1)) =
      (∏ r ∈ L, (r + 1)) * ((∏ p ∈ V \ L, (p + 1)) * (∏ t ∈ V, (t - 1))) := by
    rw [← prod_sdiff hLV (f := fun p => p + 1), ← prod_sdiff hLV (f := fun p => p - 1)]
    ring
  have hR : (∏ p ∈ V, p) * (∏ r ∈ L, (r + 1)) * (∏ p ∈ V \ L, (p - 1)) =
      (∏ r ∈ L, (r + 1)) * ((∏ t ∈ V, t) * (∏ p ∈ V \ L, (p - 1))) := by ring
  rw [hL, hR]
  apply Nat.mul_le_mul_left
  let I := (V \ L).image ch
  have hIsub : I ⊆ V := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact (hmap p hp).1
  rw [← prod_sdiff hIsub (f := fun t => t - 1), ← prod_sdiff hIsub (f := fun t => t)]
  have hI1 : ∏ t ∈ I, (t - 1) = ∏ p ∈ V \ L, (ch p - 1) :=
    prod_image fun x hx y hy hxy => hinj x hx y hy hxy
  have hI2 : ∏ t ∈ I, t = ∏ p ∈ V \ L, ch p :=
    prod_image fun x hx y hy hxy => hinj x hx y hy hxy
  rw [hI1, hI2]
  have hStep : (∏ p ∈ V \ L, (p + 1)) * (∏ p ∈ V \ L, (ch p - 1)) ≤
      (∏ p ∈ V \ L, ch p) * (∏ p ∈ V \ L, (p - 1)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod' fun p hp => ?_
    have hp3 : 3 ≤ p := hge p (sdiff_subset hp)
    have hc3 : 3 ≤ ch p := hge (ch p) (hmap p hp).1
    have h2c : 2 * ch p ≤ p + 1 := (hmap p hp).2
    zify [show 1 ≤ ch p by omega, show 1 ≤ p by omega]
    nlinarith
  have hRest : ∏ t ∈ V \ I, (t - 1) ≤ ∏ t ∈ V \ I, t :=
    prod_le_prod' fun t _ => Nat.sub_le t 1
  calc
    (∏ p ∈ V \ L, (p + 1)) * ((∏ t ∈ V \ I, (t - 1)) * (∏ p ∈ V \ L, (ch p - 1)))
        = (∏ t ∈ V \ I, (t - 1)) * ((∏ p ∈ V \ L, (p + 1)) * (∏ p ∈ V \ L, (ch p - 1))) := by ring
    _ ≤ (∏ t ∈ V \ I, t) * ((∏ p ∈ V \ L, ch p) * (∏ p ∈ V \ L, (p - 1))) :=
        Nat.mul_le_mul hRest hStep
    _ = (∏ t ∈ V \ I, t) * (∏ p ∈ V \ L, ch p) * (∏ p ∈ V \ L, (p - 1)) := by ring

private lemma pow4_ico_bound (k : ℕ) :
    44 * (3 * 4 ^ (2 + k)) * (∏ j ∈ Ico 2 (2 + k), 4 ^ j) ≤
      48 * (3 * 4 ^ (2 + k) - 4) * (∏ j ∈ Ico 2 (2 + k), (4 ^ j - 1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsucc : 2 + (k + 1) = (2 + k) + 1 := by omega
    rw [hsucc, prod_Ico_succ_top (by omega : 2 ≤ 2 + k),
      prod_Ico_succ_top (by omega : 2 ≤ 2 + k)]
    set m := 2 + k
    set w := (4 : ℕ) ^ m
    have hw : 16 ≤ w := by
      calc (16 : ℕ) = 4 ^ 2 := by decide
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hw1 : (4 : ℕ) ^ (m + 1) = 4 * w := by rw [pow_succ]; ring
    rw [hw1]
    have hstep : 4 * w * (3 * w - 4) ≤ (3 * (4 * w) - 4) * (w - 1) := by
      zify [show 4 ≤ 3 * w by omega, show 4 ≤ 3 * (4 * w) by omega, show 1 ≤ w by omega]
      nlinarith
    have hmul := Nat.mul_le_mul_right (4 * w) ih
    calc
      44 * (3 * (4 * w)) * ((∏ j ∈ Ico 2 m, 4 ^ j) * w)
          = 44 * (3 * w) * (∏ j ∈ Ico 2 m, 4 ^ j) * (4 * w) := by ring
      _ ≤ 48 * (3 * w - 4) * (∏ j ∈ Ico 2 m, (4 ^ j - 1)) * (4 * w) := hmul
      _ = 48 * (4 * w * (3 * w - 4)) * (∏ j ∈ Ico 2 m, (4 ^ j - 1)) := by ring
      _ ≤ 48 * ((3 * (4 * w) - 4) * (w - 1)) * (∏ j ∈ Ico 2 m, (4 ^ j - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hstep)
      _ = 48 * (3 * (4 * w) - 4) * ((∏ j ∈ Ico 2 m, (4 ^ j - 1)) * (w - 1)) := by ring

private lemma pow4_finset_bound (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j) :
    11 * (∏ j ∈ J, 4 ^ j) ≤ 12 * (∏ j ∈ J, (4 ^ j - 1)) := by
  let k := J.sup id
  have hsub : J ⊆ Ico 2 (2 + k) := by
    intro j hj
    have hle : j ≤ k := le_sup (f := id) hj
    exact mem_Ico.mpr ⟨hJ j hj, by omega⟩
  have hico := pow4_ico_bound k
  have h3le : 3 * 4 ^ (2 + k) - 4 ≤ 3 * 4 ^ (2 + k) := Nat.sub_le _ _
  have hico2 : 44 * (3 * 4 ^ (2 + k)) * (∏ j ∈ Ico 2 (2 + k), 4 ^ j) ≤
      48 * (3 * 4 ^ (2 + k)) * (∏ j ∈ Ico 2 (2 + k), (4 ^ j - 1)) :=
    hico.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 h3le))
  have hpos : 0 < 4 * (3 * 4 ^ (2 + k)) := by positivity
  have h11 : 11 * (∏ j ∈ Ico 2 (2 + k), 4 ^ j) ≤ 12 * (∏ j ∈ Ico 2 (2 + k), (4 ^ j - 1)) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      4 * (3 * 4 ^ (2 + k)) * (11 * ∏ j ∈ Ico 2 (2 + k), 4 ^ j)
          = 44 * (3 * 4 ^ (2 + k)) * ∏ j ∈ Ico 2 (2 + k), 4 ^ j := by ring
      _ ≤ 48 * (3 * 4 ^ (2 + k)) * ∏ j ∈ Ico 2 (2 + k), (4 ^ j - 1) := hico2
      _ = 4 * (3 * 4 ^ (2 + k)) * (12 * ∏ j ∈ Ico 2 (2 + k), (4 ^ j - 1)) := by ring
  rw [← prod_sdiff hsub (f := fun j => 4 ^ j), ← prod_sdiff hsub (f := fun j => 4 ^ j - 1)] at h11
  have hdiff_pos : 0 < ∏ j ∈ Ico 2 (2 + k) \ J, (4 ^ j - 1) :=
    prod_pos fun j hj => by
      have hj2 : 2 ≤ j := (mem_Ico.mp (sdiff_subset hj)).1
      have : 16 ≤ 4 ^ j := (by decide : 16 = 4 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hj2
      omega
  have hdiff_le : ∏ j ∈ Ico 2 (2 + k) \ J, (4 ^ j - 1) ≤ ∏ j ∈ Ico 2 (2 + k) \ J, 4 ^ j :=
    prod_le_prod' fun j _ => Nat.sub_le _ 1
  apply Nat.le_of_mul_le_mul_left _ hdiff_pos
  calc
    (∏ j ∈ Ico 2 (2 + k) \ J, (4 ^ j - 1)) * (11 * ∏ j ∈ J, 4 ^ j)
        ≤ (∏ j ∈ Ico 2 (2 + k) \ J, 4 ^ j) * (11 * ∏ j ∈ J, 4 ^ j) :=
        Nat.mul_le_mul_right _ hdiff_le
    _ = 11 * ((∏ j ∈ Ico 2 (2 + k) \ J, 4 ^ j) * ∏ j ∈ J, 4 ^ j) := by ring
    _ ≤ 12 * ((∏ j ∈ Ico 2 (2 + k) \ J, (4 ^ j - 1)) * ∏ j ∈ J, (4 ^ j - 1)) := h11
    _ = (∏ j ∈ Ico 2 (2 + k) \ J, (4 ^ j - 1)) * (12 * ∏ j ∈ J, (4 ^ j - 1)) := by ring

private lemma leaf_is_odd_mersenne {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hr7 : r ≠ 7)
    (hnot3 : ¬ 3 ∣ r + 1) (hempty : (r + 1).primeFactors.filter (3 < ·) = ∅) :
    ∃ j : ℕ, 2 ≤ j ∧ r + 1 = 2 * 4 ^ j := by
  have hoc : ordCompl[2] (r + 1) = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp2 : p ≠ 2 := fun h =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : r + 1 ≠ 0) (h ▸ hdvd)
    have hpr : p ∣ r + 1 := hdvd.trans (Nat.ordCompl_dvd _ _)
    have hp3 : p ≠ 3 := fun h => hnot3 (h ▸ hpr)
    have hpgt : 3 < p := by have := hp.two_le; omega
    have hmem : p ∈ (r + 1).primeFactors.filter (3 < ·) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩, hpgt⟩
    rw [hempty] at hmem
    exact notMem_empty p hmem
  set k := (r + 1).factorization 2
  have hpow : r + 1 = 2 ^ k := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    rw [hoc, mul_one] at h
    exact h.symm
  have hk_odd : k % 2 = 1 := by
    by_contra heven
    have hk2 : k = 2 * (k / 2) := by omega
    set m := k / 2
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [hk2, this] at hpow
      norm_num at hpow
      omega
    have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    have hfac : (2 ^ m - 1) * (2 ^ m + 1) = r := by
      have hsq : (2 ^ m) ^ 2 = r + 1 := by rw [← pow_mul, mul_comm m 2, ← hk2]; exact hpow.symm
      zify [show 1 ≤ 2 ^ m by omega]
      nlinarith
    rcases hr.eq_one_or_self_of_dvd (2 ^ m - 1) ⟨2 ^ m + 1, hfac.symm⟩ with h1 | hself
    · have : 2 ^ m = 2 := by omega
      have : m = 1 := by
        by_contra hmne
        have : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hk2, this] at hpow
      norm_num at hpow
      omega
    · rw [hself] at hfac
      have : 2 ^ m + 1 = 1 := by nlinarith [hr.pos]
      omega
  set j := k / 2
  have hkj : k = 2 * j + 1 := by omega
  have hpow' : r + 1 = 2 * 4 ^ j := by
    rw [hpow, hkj, pow_succ, pow_mul]
    norm_num; ring
  refine ⟨j, ?_, hpow'⟩
  by_contra hlt
  have : j = 0 ∨ j = 1 := by omega
  rcases this with h0 | h1
  · rw [h0] at hpow'; norm_num at hpow'; omega
  · rw [h1] at hpow'; norm_num at hpow'; omega

private lemma saturated_stage_eq {a d1 d2 d3 α1 α2 α3 α4 β1 β2 β3 β4 : ℕ}
    (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (h34 : d3 ≤ a)
    (hSumB : β1 + β2 + β3 + β4 = 8)
    (hb1 : 2 ≤ β1) (hb2 : 0 < β2) (hb3 : 0 < β3) (hb4 : 0 < β4)
    (hSumA : α1 + α2 + α3 + α4 + 12 = a)
    (hE1 : d1 ≤ α1 + 3 * β1 / 2)
    (hE2 : d2 - d1 ≤ α2 + 3 * β2 / 2)
    (hE3 : d3 - d2 ≤ α3 + 3 * β3 / 2)
    (hE4 : a - d3 ≤ α4 + 3 * β4 / 2) :
    β1 = 2 ∧ α1 + 3 = d1 := by
  have hsum12 : 12 ≤ 3 * β1 / 2 + 3 * β2 / 2 + 3 * β3 / 2 + 3 * β4 / 2 := by omega
  have hq1 : 2 * (3 * β1 / 2) ≤ 3 * β1 := by omega
  have hq2 : 2 * (3 * β2 / 2) ≤ 3 * β2 := by omega
  have hq3 : 2 * (3 * β3 / 2) ≤ 3 * β3 := by omega
  have hq4 : 2 * (3 * β4 / 2) ≤ 3 * β4 := by omega
  have he1 : 2 * (3 * β1 / 2) = 3 * β1 := by omega
  have he2 : 2 * (3 * β2 / 2) = 3 * β2 := by omega
  have he3 : 2 * (3 * β3 / 2) = 3 * β3 := by omega
  have he4 : 2 * (3 * β4 / 2) = 3 * β4 := by omega
  have hβ1 : β1 = 2 := by omega
  have hβ2 : β2 = 2 := by omega
  have hβ3 : β3 = 2 := by omega
  have hβ4 : β4 = 2 := by omega
  subst hβ1 hβ2 hβ3 hβ4
  exact ⟨rfl, by omega⟩

private lemma final_arith_contra {q w : ℕ} (hq : 539 ≤ q) (hw : 32 ≤ w)
    (h : 11 * (w * 9 * q) ≤ 12 * ((8 * w + 1) * (q + 1))) : False := by
  nlinarith

set_option maxHeartbeats 2500000 in
theorem no_saturated_candidate {a : ℕ} (hOdd : Odd a)
    (hDis : Disjoint
      ((fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p + 1).primeFactors.filter (3 < ·)))^[a + 1]
        ((2 ^ a + 1).primeFactors.filter (3 < ·)))
      {7, 17, 67, 83, 331, 661})
    (hBalance :
      let roots := (2 ^ a + 1).primeFactors.filter (3 < ·)
      let Q := (fun s : Finset ℕ => s ∪ s.biUnion
        (fun p => (p + 1).primeFactors.filter (3 < ·)))^[a + 1] roots
      (2 ^ a + 1) * 8192 * (∏ p ∈ Q, (p + 1)) = 2 ^ (a + 1) * 6561 * (∏ p ∈ Q, p))
    (hSieve : ∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2 * d) ≠ d)
    (hCount : padicValNat 3 a + (a.primeFactorsList.filter (fun p => p % 3 = 2)).length = 4)
    (hNoOne : ∀ p : ℕ, p.Prime → p ∣ a → p % 3 ≠ 1) : False := by
  classical
  -- Step 1: Extract the four prime factors of `a` with `p1 ≥ 269` and `p1 % 3 = 2`.
  obtain ⟨hlen, p1, hp1_mem, hp1_ge, hp1_mod⟩ :=
    exists_large_prime_factor hOdd hSieve hCount hNoOne
  have ha0 : a ≠ 0 := hOdd.pos.ne'
  obtain ⟨hp1_prime, hp1_dvd⟩ := (Nat.mem_primeFactorsList ha0).mp hp1_mem
  have hp1_odd : Odd p1 := odd_dvd_of_odd hOdd hp1_dvd
  let L0 := a.primeFactorsList.erase p1
  have hPerm : (p1 :: L0).Perm a.primeFactorsList := (List.perm_cons_erase hp1_mem).symm
  have hL0_len : L0.length = 3 := by
    have := hPerm.length_eq
    simp only [List.length_cons, hlen] at this
    omega
  obtain ⟨p2, p3, p4, hL0_eq⟩ : ∃ p2 p3 p4, L0 = [p2, p3, p4] := by
    match L0, hL0_len with
    | [p2, p3, p4], _ => exact ⟨p2, p3, p4, rfl⟩
  have ha_eq : a = p1 * p2 * p3 * p4 := by
    have hprod := hPerm.prod_eq
    rw [Nat.prod_primeFactorsList ha0, hL0_eq] at hprod
    simpa [mul_assoc] using hprod.symm
  have hmem_of_L0 (x : ℕ) (hx : x ∈ L0) : x.Prime ∧ Odd x ∧ (x = 3 ∨ x % 3 = 2) := by
    have hma : x ∈ a.primeFactorsList := List.mem_of_mem_erase hx
    obtain ⟨hP, hDvd⟩ := (Nat.mem_primeFactorsList ha0).mp hma
    have hne1 := hNoOne x hP hDvd
    refine ⟨hP, odd_dvd_of_odd hOdd hDvd, ?_⟩
    by_cases h0 : x % 3 = 0
    · left; exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · right; omega
  have hp2_info := hmem_of_L0 p2 (by simp [hL0_eq])
  have hp3_info := hmem_of_L0 p3 (by simp [hL0_eq])
  have hp4_info := hmem_of_L0 p4 (by simp [hL0_eq])

  -- Step 2: Set up the SeedForest decomposition (following Erdos1052SeedStages).
  let largePrimeFactors (x : ℕ) := x.primeFactors.filter (3 < ·)
  let seed (m : ℕ) : ℕ := 2 ^ m + 1
  let children (p : ℕ) := largePrimeFactors (p + 1)
  let support (m : ℕ) :=
    (fun S : Finset ℕ => S ∪ S.biUnion children)^[m + 1] (largePrimeFactors (seed m))
  let SimpleAboveThree (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → 3 < p → ¬ p * p ∣ x
  let shiftCharge (S : Finset ℕ) (p : ℕ) : ℕ := ∑ q ∈ S, (q + 1).factorization p
  let RootPath := ReflTransGen (fun p q => q ∈ children p)
  let RootedSupport (Q roots : Finset ℕ) : Prop :=
    roots ⊆ Q ∧
    (∀ {p q : ℕ}, p ∈ Q → q ∈ children p → q ∈ Q) ∧
    (∀ {p r : ℕ}, p ∈ Q → r ∈ roots → r ∉ children p) ∧
    (∀ {p q t : ℕ}, p ∈ Q → q ∈ Q → t ∈ children p → t ∈ children q → p = q) ∧
    (∀ {p : ℕ}, p ∈ Q → ∃ r ∈ roots, RootPath r p)

  have mem_largePrimeFactors {x p : ℕ} (hx : x ≠ 0) :
      p ∈ largePrimeFactors x ↔ p.Prime ∧ 3 < p ∧ p ∣ x := by
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, hd, _⟩, hl⟩ => ⟨hp, hl, hd⟩, fun ⟨hp, hl, hd⟩ => ⟨⟨hp, hd, hx⟩, hl⟩⟩

  have iterate_from_roots (roots : Finset ℕ) (n : ℕ) :
      ∀ p ∈ (fun S : Finset ℕ => S ∪ S.biUnion children)^[n] roots,
        ∃ r ∈ roots, RootPath r p := by
    induction n with
    | zero => intro p hp; exact ⟨p, hp, .refl⟩
    | succ n ih =>
      intro p hp
      rw [iterate_succ_apply'] at hp
      rcases mem_union.mp hp with hOld | hNew
      · exact ih p hOld
      · obtain ⟨q, hq, hEdge⟩ := mem_biUnion.mp hNew
        obtain ⟨r, hr, hPath⟩ := ih q hq
        exact ⟨r, hr, hPath.tail hEdge⟩

  have hPrimes : ∀ p ∈ support a, p.Prime ∧ 3 < p :=
    fun p hp => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp

  have hForestAll : RootedSupport (support a) (largePrimeFactors (seed a)) ∧
      SimpleAboveThree (seed a) ∧ ∀ p ∈ support a, SimpleAboveThree (p + 1) := by
    have hPrime2 (p : ℕ) (hp : p ∈ support a) : p.Prime ∧ p ≠ 2 :=
      ⟨(hPrimes p hp).1, by have := (hPrimes p hp).2; omega⟩
    have hK : ∀ p : ℕ, p.Prime → p ∣ 6561 → p ∈ ({3} : Finset ℕ) := by
      intro p hp hd
      exact mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow (n := 8) hd))
    obtain ⟨hClosed, hRoot, hUnique, hNoParent, hSimple, hSimpleShift, _⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := a) (K := 6561) (K' := 8192)
        hPrime2 hK (by simpa only [seed, support] using hBalance)
    have hSmall (p : ℕ) (hp : 3 < p) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) := by simp; omega
    have hFacts (p : ℕ) (hp : p ∈ largePrimeFactors (seed a)) :=
      (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr; obtain ⟨hP, hL, hD⟩ := hFacts r hr
      exact hRoot r hP (hSmall r hL).1 (hSmall r hL).2 hD
    · intro p q hp hq
      obtain ⟨hP, hL, hD⟩ :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hq
      exact hClosed q hP (hSmall q hL).1 (hSmall q hL).2 p hp hD
    · intro p r hp hr hChild
      obtain ⟨hP, hL, hD⟩ := hFacts r hr
      exact hNoParent r hP (hSmall r hL).1 (hSmall r hL).2 hD p hp
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hChild).2.2
    · intro p q t hp hq ht ht'
      obtain ⟨hP, hL, hD⟩ :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht
      exact hUnique t hP (hSmall t hL).1 (hSmall t hL).2 p hp q hq hD
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht').2.2
    · intro p hp; exact iterate_from_roots _ _ p hp
    · intro r hr hl; exact hSimple r hr (hSmall r hl).1 (hSmall r hl).2
    · intro p hp r hr hl; exact hSimpleShift r hr (hSmall r hl).1 (hSmall r hl).2 p hp

  obtain ⟨forest, hSimple, hSimpleShift⟩ := hForestAll

  have path_mem {r p : ℕ} (hr : r ∈ largePrimeFactors (seed a)) (hPath : RootPath r p) :
      p ∈ support a := by
    induction hPath with
    | refl => exact forest.1 hr
    | tail _ edge ih => exact forest.2.1 ih edge

  have root_unique {r s p : ℕ} (hr : r ∈ largePrimeFactors (seed a))
      (hs : s ∈ largePrimeFactors (seed a)) (hR : RootPath r p) (hS : RootPath s p) : r = s := by
    induction hR with
    | refl =>
      rcases hS.cases_tail with hEq | ⟨prev, hPrev, hEdge⟩
      · exact hEq
      · exact (forest.2.2.1 (path_mem hs hPrev) hr hEdge).elim
    | @tail prev t hPrev hEdge ih =>
      rcases hS.cases_tail with hEq | ⟨other, hOther, hLast⟩
      · subst t; exact (forest.2.2.1 (path_mem hr hPrev) hs hEdge).elim
      · have hEq := forest.2.2.2.1 (path_mem hr hPrev) (path_mem hs hOther) hEdge hLast
        subst other; exact ih hOther

  let rootOf (p : ℕ) : ℕ :=
    if hp : p ∈ support a then Classical.choose (forest.2.2.2.2 hp) else p

  have root_spec {p : ℕ} (hp : p ∈ support a) :
      rootOf p ∈ largePrimeFactors (seed a) ∧ RootPath (rootOf p) p := by
    simp only [rootOf, dif_pos hp]
    exact Classical.choose_spec (forest.2.2.2.2 hp)

  have root_self {r : ℕ} (hr : r ∈ largePrimeFactors (seed a)) : rootOf r = r := by
    obtain ⟨hRoot, hPath⟩ := root_spec (forest.1 hr)
    exact root_unique hRoot hr hPath .refl

  have root_edge {p t : ℕ} (hp : p ∈ support a) (hEdge : t ∈ children p) :
      rootOf t = rootOf p := by
    obtain ⟨hRootP, hPathP⟩ := root_spec hp
    obtain ⟨hRootT, hPathT⟩ := root_spec (forest.2.1 hp hEdge)
    exact root_unique hRootT hRootP hPathT (hPathP.tail hEdge)

  let region (R : Finset ℕ) : Finset ℕ := (support a).filter (fun p => rootOf p ∈ R)

  have region_mono {R S : Finset ℕ} (hRS : R ⊆ S) : region R ⊆ region S := fun p hp => by
    obtain ⟨hpQ, hpR⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨hpQ, hRS hpR⟩

  have region_all : region (largePrimeFactors (seed a)) = support a := by
    ext p; exact ⟨fun hp => (mem_filter.mp hp).1, fun hp => mem_filter.mpr ⟨hp, (root_spec hp).1⟩⟩

  have region_sdiff (R S : Finset ℕ) : region (R \ S) = region R \ region S := by
    ext p; by_cases hp : p ∈ support a <;> simp [region, hp]

  have root_in_region {R : Finset ℕ} (hR : R ⊆ largePrimeFactors (seed a)) : R ⊆ region R :=
    fun r hr => mem_filter.mpr ⟨forest.1 (hR hr), by rwa [root_self (hR hr)]⟩

  have children_region {R : Finset ℕ} (hR : R ⊆ largePrimeFactors (seed a)) :
      (region R).biUnion children = region R \ R := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp, hChild⟩ := mem_biUnion.mp ht
      obtain ⟨hpQ, hpRoot⟩ := mem_filter.mp hp
      have htRoot : rootOf t ∈ R := by rwa [root_edge hpQ hChild]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨forest.2.1 hpQ hChild, htRoot⟩,
        fun htr => forest.2.2.1 hpQ (hR htr) hChild⟩
    · intro ht
      obtain ⟨htRegion, htNotRoot⟩ := mem_sdiff.mp ht
      obtain ⟨htQ, htRoot⟩ := mem_filter.mp htRegion
      rcases (root_spec htQ).2.cases_tail with hEq | ⟨prev, hPrev, hEdge⟩
      · exact (htNotRoot (hEq ▸ htRoot)).elim
      · have hp := path_mem (hR htRoot) hPrev
        have hpRoot : rootOf prev ∈ R := by rwa [← root_edge hp hEdge]
        exact mem_biUnion.mpr ⟨prev, mem_filter.mpr ⟨hp, hpRoot⟩, hEdge⟩

  have odd_simple_factorization {x : ℕ} (hOddX : Odd x) (hSimpleX : SimpleAboveThree x) :
      x = 3 ^ (x.factorization 3) * ∏ r ∈ largePrimeFactors x, r := by
    have hPred : x - 1 + 1 = x := Nat.sub_add_cancel hOddX.pos
    have hTwo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hOddX.not_two_dvd_nat
    have hFactor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor
      (p := x - 1) (fun r hr => by
        obtain ⟨hP, hLarge, _⟩ :=
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
        rw [hPred]; exact hSimpleX r hP hLarge)
    rw [hPred, hTwo, pow_zero, one_mul] at hFactor
    simpa only [largePrimeFactors, hPred] using hFactor

  have region_balance {x : ℕ} (hOddX : Odd x) (hSimpleX : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ largePrimeFactors (seed a)) :
      let S := region (largePrimeFactors x)
      x * (∏ p ∈ S, (p + 1)) =
        2 ^ (shiftCharge S 2) * 3 ^ (x.factorization 3 + shiftCharge S 3) * ∏ p ∈ S, p := by
    intro S
    let R := largePrimeFactors x
    have hSub : S ⊆ support a := filter_subset _ _
    have hRSub : R ⊆ S := root_in_region hRoots
    have hDisjoint : (S : Set ℕ).PairwiseDisjoint children := fun p hp q hq hn =>
      disjoint_left.mpr fun t ht ht' => hn (forest.2.2.2.1 (hSub hp) (hSub hq) ht ht')
    have hChildProduct : (∏ p ∈ S, ∏ q ∈ children p, q) = ∏ p ∈ S \ R, p := by
      rw [← prod_biUnion hDisjoint, children_region hRoots]
    have hTerms := prod_congr (s₁ := S) (s₂ := S) rfl (fun p hp =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := p)
        (fun r hr => by
          obtain ⟨hP, hLarge, _⟩ :=
            OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
          exact hSimpleShift p (hSub hp) r hP hLarge))
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
      hChildProduct] at hTerms
    calc
      _ = (3 ^ (x.factorization 3) * ∏ r ∈ R, r) *
          (2 ^ (shiftCharge S 2) * 3 ^ (shiftCharge S 3) * ∏ p ∈ S \ R, p) :=
        congrArg₂ Nat.mul (odd_simple_factorization hOddX hSimpleX) hTerms
      _ = 2 ^ (shiftCharge S 2) * (3 ^ (x.factorization 3) * 3 ^ (shiftCharge S 3)) *
          ((∏ p ∈ S \ R, p) * (∏ r ∈ R, r)) := by ac_rfl
      _ = _ := by rw [← pow_add, prod_sdiff hRSub]

  have region_cost {x : ℕ} (hOddX : Odd x) (hSimpleX : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ largePrimeFactors (seed a)) :
      let S := region (largePrimeFactors x)
      x ≤ 2 ^ (shiftCharge S 2) * 3 ^ (x.factorization 3 + shiftCharge S 3) := by
    intro S
    have hSub : S ⊆ support a := filter_subset _ _
    have hPositive : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hPrimes p (hSub hp)).1.pos
    apply Nat.le_of_mul_le_mul_right _ hPositive
    calc
      _ ≤ x * (∏ p ∈ S, (p + 1)) := Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => Nat.le_succ p)
      _ = _ := region_balance hOddX hSimpleX hRoots

  have seedOdd {m : ℕ} (hm : m ≠ 0) : Odd (seed m) :=
    (Even.pow_of_ne_zero (by decide : Even 2) hm).add_one

  have hTotal : shiftCharge (support a) 2 + 12 = a ∧
      (seed a).factorization 3 + shiftCharge (support a) 3 = 8 := by
    have hProduct := region_balance (seedOdd ha0) hSimple (Subset.refl _)
    dsimp only at hProduct
    rw [region_all] at hProduct
    have hPos : 0 < ∏ p ∈ support a, p := prod_pos fun p hp => (hPrimes p hp).1.pos
    have hEq : 2 ^ (shiftCharge (support a) 2 + 13) *
        3 ^ ((seed a).factorization 3 + shiftCharge (support a) 3) = 2 ^ (a + 1) * 3 ^ 8 := by
      apply Nat.eq_of_mul_eq_mul_right hPos
      rw [pow_add (2 : ℕ) (shiftCharge (support a) 2) 13, show (2 : ℕ) ^ 13 = 8192 by decide]
      calc
        _ = (2 ^ (shiftCharge (support a) 2) *
            3 ^ ((seed a).factorization 3 + shiftCharge (support a) 3) *
            ∏ p ∈ support a, p) * 8192 := by ac_rfl
        _ = (seed a * 8192) * (∏ p ∈ support a, (p + 1)) := by rw [← hProduct]; ac_rfl
        _ = _ := hBalance
    have hTwo := congrArg (padicValNat 2) hEq
    have hThree := congrArg (padicValNat 3) hEq
    rw [padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3),
        padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3)] at hTwo
    rw [padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2),
        padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2)] at hThree
    exact ⟨by omega, hThree⟩

  have seed_dvd_of_odd {d : ℕ} (hDiv : d ∣ a) : seed d ∣ seed a := by
    obtain ⟨k, hk⟩ := hDiv
    have hProd : Odd (d * k) := hk ▸ hOdd
    rw [hk]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed
      (Nat.odd_mul.mp hProd).2

  have large_factors_mono {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hDiv : m ∣ n) :
      largePrimeFactors m ⊆ largePrimeFactors n := fun p hp => by
    obtain ⟨hP, hLarge, hDvd⟩ := (mem_largePrimeFactors hm).mp hp
    exact (mem_largePrimeFactors hn).mpr ⟨hP, hLarge, hDvd.trans hDiv⟩

  have large_factors_quotient {y x z : ℕ} (hy : y ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
      (hProd : z = y * x) (hSimpleZ : SimpleAboveThree z) :
      largePrimeFactors x = largePrimeFactors z \ largePrimeFactors y := by
    ext p
    rw [mem_sdiff, mem_largePrimeFactors hx, mem_largePrimeFactors hy, mem_largePrimeFactors hz]
    constructor
    · intro h
      refine ⟨⟨h.1, h.2.1, hProd ▸ h.2.2.mul_left _⟩, fun hp =>
        hSimpleZ p h.1 h.2.1 (hProd ▸ Nat.mul_dvd_mul hp.2.2 h.2.2)⟩
    · rintro ⟨⟨hP, hLarge, hDvd⟩, hn⟩
      rw [hProd] at hDvd
      exact ⟨hP, hLarge, (hP.dvd_mul.mp hDvd).resolve_left (fun hp => hn ⟨hP, hLarge, hp⟩)⟩

  -- Step 3: Stage-by-stage bounds along d1 = p1, d2 = p1*p2, d3 = p1*p2*p3, d4 = a.
  let prefixSupport (d : ℕ) := region (largePrimeFactors (seed d))
  let prefixAlpha (d : ℕ) := shiftCharge (prefixSupport d) 2
  let prefixBeta (d : ℕ) := (seed d).factorization 3 + shiftCharge (prefixSupport d) 3

  have allowance_small {b : ℕ} (hb : b ≤ 5) : 33 * 3 ^ b < 32 * 2 ^ (3 * b / 2 + 1) := by
    interval_cases b <;> decide

  have stage_bound {e alpha beta x : ℕ} (hb : beta ≤ 5)
      (hNear : 32 * 2 ^ e ≤ 33 * x) (hCost : x ≤ 2 ^ alpha * 3 ^ beta) :
      e ≤ alpha + 3 * beta / 2 := by
    by_contra! hn
    have hPow : (2 : ℕ) ^ (alpha + (3 * beta / 2 + 1)) ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hGap : 33 * (2 ^ alpha * 3 ^ beta) < 32 * 2 ^ e := calc
      _ = 2 ^ alpha * (33 * 3 ^ beta) := by ac_rfl
      _ < 2 ^ alpha * (32 * 2 ^ (3 * beta / 2 + 1)) :=
        Nat.mul_lt_mul_of_pos_left (allowance_small hb) (by positivity)
      _ = 32 * 2 ^ (alpha + (3 * beta / 2 + 1)) := by
        rw [pow_add (2 : ℕ) alpha (3 * beta / 2 + 1)]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hPow
    exact (not_lt_of_ge (hNear.trans (Nat.mul_le_mul_left _ hCost))) hGap

  have quotient_by_three_factor {d x : ℕ} (hd : Odd d) (hProduct : seed (d * 3) = seed d * x) :
      3 ∣ x := by
    obtain ⟨w, hw, hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.quotient_mod_three
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd) 1
    have hSame : seed d * w = seed d * x := calc
      _ = (2 ^ d) ^ 3 + 1 := hw
      _ = seed (d * 3) := by simp only [seed, pow_mul]
      _ = _ := hProduct
    have hEq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < seed d) hSame
    rw [← hEq]; omega

  -- Stage 1: d1 = p1
  have hDiv1 : seed p1 ∣ seed a := seed_dvd_of_odd hp1_dvd
  have hSimple1 : SimpleAboveThree (seed p1) := fun p hp hl h => hSimple p hp hl (h.trans hDiv1)
  have hRoots1 : largePrimeFactors (seed p1) ⊆ largePrimeFactors (seed a) :=
    large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv1
  have hCost1 : seed p1 ≤ 2 ^ prefixAlpha p1 * 3 ^ prefixBeta p1 :=
    region_cost (seedOdd hp1_odd.pos.ne') hSimple1 hRoots1
  have h3dvd1 : 3 ∣ seed p1 := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three p1 hp1_odd
    change 2 ^ p1 % 3 = 2 at h; change 3 ∣ 2 ^ p1 + 1; omega
  have hFact1_pos : 0 < (seed p1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) h3dvd1
  have hBad1 : ∃ q ∈ largePrimeFactors (seed p1), q % 3 = 2 := by
    have hGrow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.new_bad_root
      (d := 1) (r := p1) (by decide) hp1_odd hp1_mod (by simpa [one_mul] using hSimple1)
    have hne : ((largePrimeFactors (seed (1 * p1))).filter (fun q => q % 3 = 2)).Nonempty :=
      card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hGrow)
    obtain ⟨q, hq⟩ := hne
    rw [one_mul] at hq
    exact ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  obtain ⟨q, hq_root1, hq_mod2⟩ := hBad1
  have hq_in_S1 : q ∈ prefixSupport p1 := root_in_region hRoots1 hq_root1
  have hq_shift3 : 0 < (q + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)
  have hShift1_pos : 0 < shiftCharge (prefixSupport p1) 3 :=
    lt_of_lt_of_le hq_shift3
      (single_le_sum (f := fun r => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) hq_in_S1)
  have hBeta1_ge2 : 2 ≤ prefixBeta p1 := by change 2 ≤ (seed p1).factorization 3 + shiftCharge (prefixSupport p1) 3; omega

  -- Helper for stages 2, 3, 4:
  have stage_step {d r : ℕ} (hOddD : Odd d) (hOddR : Odd r) (hFive : 5 ≤ d)
      (hFlag : r = 3 ∨ r % 3 = 2) (hDvd : d * r ∣ a) :
      ∃ alpha beta x,
        prefixAlpha d + alpha = prefixAlpha (d * r) ∧
        prefixBeta d + beta = prefixBeta (d * r) ∧
        0 < beta ∧
        32 * 2 ^ (d * r - d) ≤ 33 * x ∧
        x ≤ 2 ^ alpha * 3 ^ beta := by
    have hDiv := seed_dvd_of_odd hDvd
    have hSimpleNew : SimpleAboveThree (seed (d * r)) := fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    obtain ⟨x, hX⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (d := d) hOddR
    change seed (d * r) = seed d * x at hX
    have hOddX : Odd x := (Nat.odd_mul.mp (hX ▸ seedOdd (Nat.mul_ne_zero hOddD.pos.ne' hOddR.pos.ne'))).2
    have hXpos := hOddX.pos
    have hXdiv : x ∣ seed (d * r) := by rw [hX]; exact dvd_mul_left _ _
    have hDividend : seed d ∣ seed (d * r) := ⟨x, hX⟩
    have hSimpleX : SimpleAboveThree x := fun p hp hL hSq => hSimpleNew p hp hL (hSq.trans hXdiv)
    have hRootsNew := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hRootsX := large_factors_mono hXpos.ne' (Nat.succ_ne_zero _) (hXdiv.trans hDiv)
    have hRootsOld := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDividend
    let S := region (largePrimeFactors x)
    let alpha := shiftCharge S 2
    let beta := x.factorization 3 + shiftCharge S 3
    have hXroots : largePrimeFactors x = largePrimeFactors (seed (d * r)) \ largePrimeFactors (seed d) :=
      large_factors_quotient (Nat.succ_ne_zero _) hXpos.ne' (Nat.succ_ne_zero _) hX hSimpleNew
    have hSupport : S = prefixSupport (d * r) \ prefixSupport d := by
      change region (largePrimeFactors x) = _; rw [hXroots, region_sdiff]
    have hSub : prefixSupport d ⊆ prefixSupport (d * r) := region_mono hRootsOld
    have hSum (p : ℕ) : shiftCharge S p + shiftCharge (prefixSupport d) p = shiftCharge (prefixSupport (d * r)) p := by
      dsimp only [shiftCharge]; rw [hSupport, sum_sdiff hSub]
    have hFact : (seed (d * r)).factorization 3 = (seed d).factorization 3 + x.factorization 3 := by
      rw [hX, Nat.factorization_mul (Nat.succ_ne_zero _) hXpos.ne', Finsupp.add_apply]
    have hBetaPos : 0 < beta := by
      rcases hFlag with rfl | hr
      · exact Nat.lt_of_lt_of_le
          (Nat.prime_three.factorization_pos_of_dvd hXpos.ne' (quotient_by_three_factor hOddD hX))
          (Nat.le_add_right _ _)
      · have hGrow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.new_bad_root
          hOddD hOddR hr hSimpleNew
        let before := (largePrimeFactors (seed d)).filter (fun p => p % 3 = 2)
        let after := (largePrimeFactors (seed (d * r))).filter (fun p => p % 3 = 2)
        change before.card < after.card at hGrow
        have hFresh : ∃ p, p ∈ after ∧ p ∉ before := by
          by_contra! hNo; exact (not_lt_of_ge (card_le_card hNo)) hGrow
        obtain ⟨p, hp, hpNot⟩ := hFresh
        obtain ⟨hpNew, hpMod⟩ := mem_filter.mp hp
        have hpX : p ∈ largePrimeFactors x := by
          rw [hXroots]; exact mem_sdiff.mpr ⟨hpNew, fun hOld => hpNot (mem_filter.mpr ⟨hOld, hpMod⟩)⟩
        have hpS : p ∈ S := root_in_region hRootsX hpX
        have hOne : 0 < (p + 1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)
        have hSummand : (p + 1).factorization 3 ≤ shiftCharge S 3 :=
          single_le_sum (f := fun r => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) hpS
        change 0 < x.factorization 3 + shiftCharge S 3; omega
    have hNear : 32 * 2 ^ (d * r - d) ≤ 33 * x := by
      have hdPow : 32 ≤ (2 : ℕ) ^ d := (by decide : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right (by decide) hFive
      have hSmall : 32 * ((2 : ℕ) ^ d + 1) ≤ 33 * 2 ^ d := by omega
      have hLe : d ≤ d * r := Nat.le_mul_of_pos_right _ hOddR.pos
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ d + 1)
      calc
        ((2 : ℕ) ^ d + 1) * (32 * 2 ^ (d * r - d))
            = (32 * ((2 : ℕ) ^ d + 1)) * 2 ^ (d * r - d) := by ring
        _ ≤ (33 * 2 ^ d) * 2 ^ (d * r - d) := Nat.mul_le_mul_right _ hSmall
        _ = 33 * 2 ^ (d + (d * r - d)) := by rw [pow_add]; ring
        _ = 33 * 2 ^ (d * r) := by rw [Nat.add_sub_cancel' hLe]
        _ ≤ 33 * (2 ^ (d * r) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = ((2 : ℕ) ^ d + 1) * (33 * x) := by
            have hX' : 2 ^ (d * r) + 1 = (2 ^ d + 1) * x := hX
            rw [hX']; ring
    refine ⟨alpha, beta, x, ?_, ?_, hBetaPos, hNear, region_cost hOddX hSimpleX hRootsX⟩
    · have := hSum 2; change alpha + prefixAlpha d = prefixAlpha (d * r) at this; omega
    · have := hSum 3
      change (seed d).factorization 3 + shiftCharge (prefixSupport d) 3 +
        (x.factorization 3 + shiftCharge S 3) =
        (seed (d * r)).factorization 3 + shiftCharge (prefixSupport (d * r)) 3
      omega

  have hOdd12 : Odd (p1 * p2) := Nat.odd_mul.mpr ⟨hp1_odd, hp2_info.2.1⟩
  have hOdd123 : Odd (p1 * p2 * p3) := Nat.odd_mul.mpr ⟨hOdd12, hp3_info.2.1⟩
  obtain ⟨α2, β2, x2, hA2, hB2, hβ2pos, hNear2, hCost2⟩ :=
    stage_step hp1_odd hp2_info.2.1 (by omega) hp2_info.2.2 ⟨p3 * p4, by rw [ha_eq]; ring⟩
  have h5_12 : 5 ≤ p1 * p2 :=
    (by omega : 5 ≤ p1).trans (Nat.le_mul_of_pos_right p1 hp2_info.1.pos)
  have h5_123 : 5 ≤ p1 * p2 * p3 :=
    h5_12.trans (Nat.le_mul_of_pos_right _ hp3_info.1.pos)
  obtain ⟨α3, β3, x3, hA3, hB3, hβ3pos, hNear3, hCost3⟩ :=
    stage_step hOdd12 hp3_info.2.1 h5_12 hp3_info.2.2 ⟨p4, by rw [ha_eq]⟩
  obtain ⟨α4, β4, x4, hA4, hB4, hβ4pos, hNear4, hCost4⟩ :=
    stage_step hOdd123 hp4_info.2.1 h5_123 hp4_info.2.2
      ⟨1, by rw [ha_eq, mul_one]⟩
  have hFullA : prefixAlpha a = shiftCharge (support a) 2 := by
    change shiftCharge (region (largePrimeFactors (seed a))) 2 = _; rw [region_all]
  have hFullB : prefixBeta a = 8 := by
    change (seed a).factorization 3 + shiftCharge (region (largePrimeFactors (seed a))) 3 = _
    rw [region_all, hTotal.2]
  rw [← ha_eq, hFullA] at hA4
  rw [← ha_eq, hFullB] at hB4
  set α1 := prefixAlpha p1
  set β1 := prefixBeta p1
  have hSumB : β1 + β2 + β3 + β4 = 8 := by omega
  have hSumA : α1 + α2 + α3 + α4 + 12 = a := by have := hTotal.1; omega
  have hE1 : p1 ≤ α1 + 3 * β1 / 2 :=
    stage_bound (by omega) (by change 32 * 2 ^ p1 ≤ 33 * (2 ^ p1 + 1); omega) hCost1
  have hE2 : p1 * p2 - p1 ≤ α2 + 3 * β2 / 2 := stage_bound (by omega) hNear2 hCost2
  have hE3 : p1 * p2 * p3 - p1 * p2 ≤ α3 + 3 * β3 / 2 := stage_bound (by omega) hNear3 hCost3
  have hE4 : a - p1 * p2 * p3 ≤ α4 + 3 * β4 / 2 := by
    rw [← ha_eq] at hNear4; exact stage_bound (by omega) hNear4 hCost4
  have hle12 : p1 ≤ p1 * p2 := Nat.le_mul_of_pos_right p1 hp2_info.1.pos
  have hle23 : p1 * p2 ≤ p1 * p2 * p3 := Nat.le_mul_of_pos_right _ hp3_info.1.pos
  have hle34 : p1 * p2 * p3 ≤ a := by rw [ha_eq]; exact Nat.le_mul_of_pos_right _ hp4_info.1.pos
  obtain ⟨hβ1_eq, hα1_eq⟩ := saturated_stage_eq hle12 hle23 hle34 hSumB
    hBeta1_ge2 hβ2pos hβ3pos hβ4pos hSumA hE1 hE2 hE3 hE4

  -- Step 4: Analyze S1 = prefixSupport p1 with β1 = 2 and α1 = p1 - 3.
  let S1 := prefixSupport p1
  have hBal1 : seed p1 * (∏ p ∈ S1, (p + 1)) = 2 ^ α1 * 9 * ∏ p ∈ S1, p := by
    have h := region_balance (seedOdd hp1_odd.pos.ne') hSimple1 hRoots1
    change seed p1 * (∏ p ∈ S1, (p + 1)) = 2 ^ α1 * 3 ^ β1 * ∏ p ∈ S1, p at h
    rw [hβ1_eq] at h
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using h
  have hShift1_eq : shiftCharge S1 3 = 1 := by
    have h1 : (seed p1).factorization 3 + shiftCharge (prefixSupport p1) 3 = 2 := hβ1_eq
    have h2 : shiftCharge S1 3 = shiftCharge (prefixSupport p1) 3 := rfl
    omega
  have hq_shift_eq : (q + 1).factorization 3 = 1 := by
    have hle : (q + 1).factorization 3 ≤ shiftCharge S1 3 :=
      single_le_sum (f := fun r => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) hq_in_S1
    omega
  have hS1_sub : S1 ⊆ support a := filter_subset _ _
  let V := S1.erase q
  have hV_not3 : ∀ p ∈ V, ¬ 3 ∣ p + 1 := by
    intro p hpV hd3
    obtain ⟨hpne, hpS1⟩ := mem_erase.mp hpV
    have hpos_p : 0 < (p + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd3
    have hsub2 : ({p, q} : Finset ℕ) ⊆ S1 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 := sum_le_sum_of_subset_of_nonneg (f := fun r => (r + 1).factorization 3) hsub2
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hpne] at hsum2
    change _ ≤ shiftCharge S1 3 at hsum2
    omega

  -- Step 5: Lower bound q ≥ 539.
  obtain ⟨hq_prime, hq_gt3, hq_dvd⟩ := (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hq_root1
  have hq_ge : 539 ≤ q := by
    have h := prime_dvd_two_pow_add_one_ge hp1_prime hp1_odd hq_prime hq_gt3 hq_dvd
    omega

  -- Step 6: Chain telescoping bound on V = S1.erase q.
  let L := V.filter (fun p => children p = ∅)
  have hLV : L ⊆ V := filter_subset _ _
  let ch : ℕ → ℕ := fun p =>
    if h : (children p).Nonempty then (children p).min' h else 0
  have hV_ge3 : ∀ p ∈ V, 3 ≤ p := fun p hp =>
    (hPrimes p (hS1_sub (mem_of_mem_erase hp))).2.le
  have hch_mem : ∀ p ∈ V \ L, ch p ∈ children p := by
    intro p hp
    have hne : (children p).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hem⟩)
    simp only [ch, dif_pos hne]
    exact min'_mem _ hne
  have hch_map : ∀ p ∈ V \ L, ch p ∈ V ∧ 2 * ch p ≤ p + 1 := by
    intro p hp
    have hpS1 : p ∈ S1 := mem_of_mem_erase (mem_sdiff.mp hp).1
    have hpQ : p ∈ support a := hS1_sub hpS1
    have hc_ch : ch p ∈ children p := hch_mem p hp
    have hc_S1 : ch p ∈ S1 := by
      have hEdge := root_edge hpQ hc_ch
      exact mem_filter.mpr ⟨forest.2.1 hpQ hc_ch, hEdge ▸ (mem_filter.mp hpS1).2⟩
    have hc_neq : ch p ≠ q := fun heq =>
      forest.2.2.1 hpQ (hRoots1 hq_root1) (heq ▸ hc_ch)
    refine ⟨mem_erase.mpr ⟨hc_neq, hc_S1⟩, ?_⟩
    obtain ⟨hcP, hc3, hcdvd⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hc_ch
    have hpP := (hPrimes p hpQ).1
    have hp3 := (hPrimes p hpQ).2
    have h2dvd : 2 ∣ p + 1 := Even.two_dvd (hpP.odd_of_ne_two (by omega)).add_one
    have hcop : Nat.Coprime 2 (ch p) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (hcP.odd_of_ne_two (by omega)).not_two_dvd_nat
    exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2dvd hcdvd)
  have hch_inj : ∀ p1' ∈ V \ L, ∀ p2' ∈ V \ L, ch p1' = ch p2' → p1' = p2' := by
    intro p1' hp1' p2' hp2' heq
    have h1 := hch_mem p1' hp1'
    have h2 := hch_mem p2' hp2'
    rw [heq] at h1
    exact forest.2.2.2.1 (hS1_sub (mem_of_mem_erase (mem_sdiff.mp hp1').1))
      (hS1_sub (mem_of_mem_erase (mem_sdiff.mp hp2').1)) h1 h2
  have hChain := chain_prod_bound V L ch hLV hV_ge3 hch_map hch_inj

  -- Step 7: Telescoping bound 11 * ∏_{r ∈ L} (r + 1) ≤ 12 * ∏_{r ∈ L} (r - 1).
  have hL_mersenne : ∀ r ∈ L, ∃ j : ℕ, 2 ≤ j ∧ r + 1 = 2 * 4 ^ j := by
    intro r hrL
    have hrV : r ∈ V := hLV hrL
    have hrQ : r ∈ support a := hS1_sub (mem_of_mem_erase hrV)
    have hr7 : r ≠ 7 := fun h7 =>
      (disjoint_left.mp hDis hrQ) (by simp [h7])
    exact leaf_is_odd_mersenne (hPrimes r hrQ).1 (hPrimes r hrQ).2 hr7
      (hV_not3 r hrV) (mem_filter.mp hrL).2
  let jOf : ℕ → ℕ := fun r => (r + 1).factorization 2 / 2
  have hj_spec : ∀ r ∈ L, 2 ≤ jOf r ∧ r + 1 = 2 * 4 ^ (jOf r) := by
    intro r hrL
    obtain ⟨j, hj2, heq⟩ := hL_mersenne r hrL
    have hval : (r + 1).factorization 2 = 2 * j + 1 := by
      rw [heq, show 2 * 4 ^ j = 2 ^ (2 * j + 1) by rw [pow_succ, pow_mul]; norm_num; ring,
        Nat.prime_two.factorization_pow]
      simp
    have hjeq : jOf r = j := by dsimp [jOf]; rw [hval]; omega
    exact ⟨hjeq ▸ hj2, hjeq ▸ heq⟩
  have hj_inj : Set.InjOn jOf (L : Set ℕ) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (hj_spec r1 hr1).2
    have h2 := (hj_spec r2 hr2).2
    rw [heq] at h1
    omega
  let J := L.image jOf
  have hJ_ge2 : ∀ j ∈ J, 2 ≤ j := by
    intro j hj
    obtain ⟨r, hrL, rfl⟩ := mem_image.mp hj
    exact (hj_spec r hrL).1
  have hJ_bound := pow4_finset_bound J hJ_ge2
  have hL_prod_plus : ∏ r ∈ L, (r + 1) = 2 ^ L.card * ∏ j ∈ J, 4 ^ j := by
    calc
      ∏ r ∈ L, (r + 1) = ∏ r ∈ L, (2 * 4 ^ (jOf r)) := prod_congr rfl fun r hr => (hj_spec r hr).2
      _ = (∏ _r ∈ L, 2) * (∏ r ∈ L, 4 ^ (jOf r)) := prod_mul_distrib
      _ = 2 ^ L.card * ∏ j ∈ J, 4 ^ j := by
        rw [prod_const, prod_image fun x hx y hy hxy => hj_inj hx hy hxy]
  have hL_prod_minus : ∏ r ∈ L, (r - 1) = 2 ^ L.card * ∏ j ∈ J, (4 ^ j - 1) := by
    calc
      ∏ r ∈ L, (r - 1) = ∏ r ∈ L, (2 * (4 ^ (jOf r) - 1)) := prod_congr rfl fun r hr => by
        have h := (hj_spec r hr).2
        have h4 : 1 ≤ 4 ^ jOf r := Nat.one_le_pow _ _ (by decide)
        omega
      _ = (∏ _r ∈ L, 2) * (∏ r ∈ L, (4 ^ (jOf r) - 1)) := prod_mul_distrib
      _ = 2 ^ L.card * ∏ j ∈ J, (4 ^ j - 1) := by
        rw [prod_const, prod_image fun x hx y hy hxy => hj_inj hx hy hxy]
  have hL_ratio : 11 * (∏ r ∈ L, (r + 1)) ≤ 12 * (∏ r ∈ L, (r - 1)) := by
    rw [hL_prod_plus, hL_prod_minus]
    calc
      11 * (2 ^ L.card * ∏ j ∈ J, 4 ^ j) = 2 ^ L.card * (11 * ∏ j ∈ J, 4 ^ j) := by ring
      _ ≤ 2 ^ L.card * (12 * ∏ j ∈ J, (4 ^ j - 1)) := Nat.mul_le_mul_left _ hJ_bound
      _ = 12 * (2 ^ L.card * ∏ j ∈ J, (4 ^ j - 1)) := by ring

  -- Step 8: Combine with `hChain` and `hBal1` to obtain the final contradiction.
  have hV_ratio : 11 * (∏ p ∈ V, (p + 1)) ≤ 12 * (∏ p ∈ V, p) := by
    have hpos_Lm : 0 < ∏ r ∈ L, (r - 1) :=
      prod_pos fun r hr => by have := hV_ge3 r (hLV hr); omega
    apply Nat.le_of_mul_le_mul_right _ hpos_Lm
    calc
      11 * (∏ p ∈ V, (p + 1)) * (∏ r ∈ L, (r - 1))
          = 11 * ((∏ p ∈ V, (p + 1)) * (∏ r ∈ L, (r - 1))) := by ring
      _ ≤ 11 * ((∏ p ∈ V, p) * (∏ r ∈ L, (r + 1))) := Nat.mul_le_mul_left 11 hChain
      _ = (∏ p ∈ V, p) * (11 * (∏ r ∈ L, (r + 1))) := by ring
      _ ≤ (∏ p ∈ V, p) * (12 * (∏ r ∈ L, (r - 1))) := Nat.mul_le_mul_left _ hL_ratio
      _ = 12 * (∏ p ∈ V, p) * (∏ r ∈ L, (r - 1)) := by ring
  have hS1_eq : insert q V = S1 := insert_erase hq_in_S1
  have hq_notV : q ∉ V := notMem_erase q S1
  rw [← hS1_eq, prod_insert hq_notV, prod_insert hq_notV] at hBal1
  have hpos_Vp : 0 < ∏ p ∈ V, p := prod_pos fun p hp => by have := hV_ge3 p hp; omega
  have hFinal : 11 * (2 ^ α1 * 9 * q) ≤ 12 * (seed p1 * (q + 1)) := by
    apply Nat.le_of_mul_le_mul_right _ hpos_Vp
    calc
      11 * (2 ^ α1 * 9 * q) * ∏ p ∈ V, p
          = 11 * (2 ^ α1 * 9 * (q * ∏ p ∈ V, p)) := by ring
      _ = 11 * (seed p1 * ((q + 1) * ∏ p ∈ V, (p + 1))) := by rw [← hBal1]
      _ = seed p1 * (q + 1) * (11 * ∏ p ∈ V, (p + 1)) := by ring
      _ ≤ seed p1 * (q + 1) * (12 * ∏ p ∈ V, p) := Nat.mul_le_mul_left _ hV_ratio
      _ = 12 * (seed p1 * (q + 1)) * ∏ p ∈ V, p := by ring
  have hseed_eq : seed p1 = 8 * 2 ^ α1 + 1 := by
    change 2 ^ p1 + 1 = 8 * 2 ^ α1 + 1
    rw [← hα1_eq, pow_add]; norm_num; ring
  have h2α1_ge : 32 ≤ 2 ^ α1 := by
    have : 5 ≤ α1 := by omega
    calc (32 : ℕ) = 2 ^ 5 := by decide
      _ ≤ 2 ^ α1 := Nat.pow_le_pow_right (by decide) this
  rw [hseed_eq] at hFinal
  exact final_arith_contra hq_ge h2α1_ge hFinal

end Erdos1052Saturated

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a _ hOdd
  dsimp only
  intro hDis _ hBalance hSieve hCount hNoOne _
  exact (Erdos1052Saturated.no_saturated_candidate hOdd hDis hBalance hSieve hCount hNoOne).elim
