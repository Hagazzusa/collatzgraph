import Collatz.S.S0068
import Collatz.P.S0039

open Collatz Collatz.P.S0039Aux in
theorem Collatz.P.S0068 : Collatz.S.S0068 := by
  classical
  intro C hverified hdip x hx
  by_contra hreach
  have hlarge (t : ℕ) : C < T^[t] x := by
    by_contra! ht
    obtain ⟨j, hj⟩ := hverified _ (iter_pos hx t) ht
    exact hreach ⟨j + t, by rw [Function.iterate_add_apply, hj]⟩
  have hex : ∃ m : ℕ, ∃ t, T^[t] x = m := ⟨x, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  change T^[t] x = m at ht
  have hmpos : 0 < m := ht ▸ iter_pos hx t
  have hmin (k : ℕ) : m ≤ T^[k] m := by
    apply Nat.find_min' hex
    exact ⟨k + t, by rw [Function.iterate_add_apply, ht]⟩
  have hmod : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
    · have h := hmin 1
      simp only [Function.iterate_one, T_even heven] at h
      omega
    · exact hodd
  have hlarge_m (i : ℕ) : C < T^[i] m := by
    simpa only [Function.iterate_add_apply, ht] using hlarge (i + t)
  have hcoeff (k : ℕ) : 2 ^ k ≤ 3 ^ oddCount T m k := by
    by_contra! hk
    obtain ⟨i, _, _, hi⟩ := hdip m k hmpos hk (hmin k)
    exact (hlarge_m i).not_ge hi
  obtain ⟨a, b, ha, hgap, happrox⟩ := exists_approx_two_over_three (3 * m) (by omega)
  obtain ⟨k, hk⟩ := oddCount_surj_of_ge hcoeff a
  have hkpos : 1 ≤ k := by
    by_contra! h
    have hzero : k = 0 := by omega
    simp [hzero, oddCount] at hk
    omega
  have hkb : k < b := by
    by_contra! h
    have hpow : (2 : ℕ) ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
    have hc := hcoeff k
    rw [hk] at hc
    omega
  let e := b - k
  have he : e + k = b := by omega
  let n := 2 ^ e * m
  obtain ⟨hiter, hpar⟩ := iter_two_pow_mul m e
  have hiter' : T^[e] n = m := hiter
  have hpar' : oddCount T n e = 0 := hpar
  have hfinal : T^[b] n = T^[k] m := by
    rw [← he, Nat.add_comm e k, Function.iterate_add_apply, hiter']
  have hcount : oddCount T n b = a := by
    rw [← he, oddCount_add, hpar', hiter', zero_add, hk]
  have hreturn : n ≤ T^[b] n := by
    rw [hfinal]
    have hlower := odd_lower_bound hmod k hkpos
    rw [hk] at hlower
    apply Nat.le_of_mul_le_mul_left (c := 3 * 2 ^ k) _ (by positivity)
    calc
      (3 * 2 ^ k) * n = 3 * m * 2 ^ b := by
        rw [← he, pow_add]
        unfold n
        ring
      _ ≤ (3 * m + 1) * 3 ^ a := happrox
      _ ≤ 3 * (2 ^ k * T^[k] m) := hlower
      _ = (3 * 2 ^ k) * T^[k] m := by ring
  obtain ⟨i, _, hodd, hsmall⟩ :=
    hdip n b (Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) e) hmpos) (by rw [hcount]; exact hgap) hreturn
  have hie : e ≤ i := by
    by_contra! hi
    have hinext : i + 1 ≤ e := by omega
    have hprefix' := oddCount_add n (i + 1) (e - (i + 1))
    have ht'' : i + 1 + (e - (i + 1)) = e := by omega
    rw [ht'', hpar'] at hprefix'
    simp only [oddCount, hodd] at hprefix'
    omega
  have hfrom : T^[i] n = T^[i - e] m := by
    conv_lhs => rw [show i = (i - e) + e by omega, Function.iterate_add_apply, hiter']
  exact (hlarge_m (i - e)).not_ge (hfrom ▸ hsmall)
