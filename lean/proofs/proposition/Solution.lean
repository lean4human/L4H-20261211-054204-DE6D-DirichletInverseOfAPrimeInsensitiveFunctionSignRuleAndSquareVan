import Target

open ArithmeticFunction

private def atPrime (p : ℕ) (hp : p.Prime) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = p then 1 else 0, by simp [Ne.symm hp.ne_zero]⟩

private theorem atPrime_mul (p : ℕ) (hp : p.Prime) (f : ArithmeticFunction ℤ)
    {n : ℕ} (hn : n ≠ 0) :
    (atPrime p hp * f) n = if p ∣ n then f (n / p) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => atPrime p hp a * f b)]
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem p (Nat.mem_divisors.mpr ⟨hd, hn⟩)]
    · simp [atPrime]
    · intro a _ ha
      simp [atPrime, ha]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ p := fun he => hd (he ▸ (Nat.mem_divisors.mp ha).1)
    simp [atPrime, hne]

private theorem inverseVanishes (p : ℕ) (hp : p.Prime) (h k : ArithmeticFunction ℤ)
    (h1 : h 1 = 1) (hh : ∀ n : ℕ, n ≠ 0 → p ∣ n → h n = 0) (hk : h * k = 1) :
    ∀ n : ℕ, n ≠ 0 → p ∣ n → k n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hpn
    have hn1 : n ≠ 1 := fun he => hp.ne_one (Nat.dvd_one.mp (he ▸ hpn))
    have hsum := congrArg (fun a : ArithmeticFunction ℤ => a n) hk
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => h a * k b),
      ArithmeticFunction.one_apply_ne hn1] at hsum
    have hrest : ∑ d ∈ n.divisors.erase 1, h d * k (n / d) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hd1, hdiv⟩ := Finset.mem_erase.mp hd
      have hdn := (Nat.mem_divisors.mp hdiv).1
      by_cases hpd : p ∣ d
      · rw [hh d (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn))) hpd, zero_mul]
      · have hfac : d * (n / d) = n := Nat.mul_div_cancel' hdn
        have hpart : p ∣ n / d := ((hp.dvd_mul).mp (by rwa [hfac])).resolve_left hpd
        have hq : n / d ≠ 0 := right_ne_zero_of_mul (by rwa [hfac])
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
        rw [ih (n / d) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)) hq hpart, mul_zero]
    rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩), hrest,
      zero_add, h1, one_mul, Nat.div_one] at hsum
    exact hsum

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp f g hf heq hfg m hm hpm
  let delta := atPrime p hp
  let h := (1 - delta) * f
  have h1 : h 1 = 1 := by
    change ((1 - delta) * f) 1 = 1
    rw [ArithmeticFunction.mul_apply_one]
    change ((1 : ArithmeticFunction ℤ) 1 - delta 1) * f 1 = 1
    simp [delta, atPrime, hp.ne_one.symm, hf]
  have hh : ∀ n : ℕ, n ≠ 0 → p ∣ n → h n = 0 := by
    intro n hn hpn
    have hnd : n / p ≠ 0 := right_ne_zero_of_mul ((Nat.mul_div_cancel' hpn) ▸ hn)
    have he := heq (n / p) (Nat.pos_of_ne_zero hnd)
    rw [Nat.mul_div_cancel' hpn] at he
    change ((1 - atPrime p hp) * f) n = 0
    rw [sub_mul, one_mul]
    change f n - (atPrime p hp * f) n = 0
    rw [atPrime_mul p hp f hn, ite_eq_left hpn, he, sub_self]
  have hunit : IsUnit h := ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by simp [h1])
  obtain ⟨u, hu⟩ := hunit
  let k : ArithmeticFunction ℤ := ↑(u⁻¹)
  have hk : h * k = 1 := by rw [← hu]; exact u.mul_inv
  have hkzero := inverseVanishes p hp h k h1 hh hk
  have hg : g = (1 - delta) * k := by
    calc
      g = 1 * g := (one_mul g).symm
      _ = (h * k) * g := by rw [hk]
      _ = ((1 - delta) * k) * (f * g) := by dsimp [h]; ring
      _ = (1 - delta) * k := by rw [hfg, mul_one]
  have happly (n : ℕ) (hn : n ≠ 0) :
      g n = k n - if p ∣ n then k (n / p) else 0 := by
    rw [hg, sub_mul, one_mul]
    change k n - (atPrime p hp * k) n = _
    rw [atPrime_mul p hp k hn]
  have hm0 : m ≠ 0 := by omega
  have hmul0 := mul_ne_zero hp.ne_zero hm0
  constructor
  · rw [happly (p * m) hmul0, ite_eq_left (dvd_mul_right p m),
      hkzero (p * m) hmul0 (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos,
      zero_sub, happly m hm0, ite_eq_right hpm, sub_zero]
  · intro r hr
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hr
    have he : p ^ r * m = p * (p * (p ^ s * m)) := by
      rw [hs, pow_add, pow_two]
      ring
    let q := p * (p ^ s * m)
    have hq0 : q ≠ 0 := mul_ne_zero hp.ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0)
    change p ^ r * m = p * q at he
    rw [he, happly (p * q) (mul_ne_zero hp.ne_zero hq0), ite_eq_left (dvd_mul_right p q),
      Nat.mul_div_cancel_left q hp.pos, hkzero (p * q) (mul_ne_zero hp.ne_zero hq0) (dvd_mul_right p q),
      hkzero q hq0 (dvd_mul_right _ _), sub_zero]
