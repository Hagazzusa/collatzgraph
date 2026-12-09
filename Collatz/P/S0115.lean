import Collatz.S.S0115
import Collatz.P.S0007
import Collatz.P.S0008
import Collatz.P.S0114

namespace Collatz.P.S0115Aux

private theorem height_bound {K p y m : ℕ} (hm : 0 < m) (hk : 0 < K) (hp : p ≤ 2*K)
    (hy : y < p^15) (ht : 2^K ≤ (y+1)^(2^m)) : K ≤ (2^22)^m := by
  let b := Nat.log 2 K
  have hklo : 2^b ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hkhi : K < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) K
  have hp' : p ≤ 2^(b+2) := by rw [show b+2 = (b+1)+1 by omega, pow_succ]; omega
  have ht' : 2^K ≤ 2^((b+2)*15*(2^m)) := by
    calc
      _ ≤ (y+1)^(2^m) := ht
      _ ≤ (p^15)^(2^m) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((2^(b+2))^15)^(2^m) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp' _) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
  have hex : K ≤ (b+2)*15*(2^m) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht'
  have hb : b < 2*m+20 := by
    by_contra! h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have hm2 : m+1 ≤ 2^m := Nat.lt_two_pow_self
    have hd2 : d+1 ≤ 2^d := Nat.lt_two_pow_self
    have hprod := Nat.mul_le_mul hm2 hd2
    have hbd : (b+2)*15 < 2^m * 1048576 * 2^d := by
      rw [hd]
      nlinarith only [hprod, Nat.zero_le (m*d)]
    have hstrict := Nat.mul_lt_mul_of_pos_right hbd (by positivity : 0 < 2^m)
    have heq : 2^b = (2^m * 1048576 * 2^d) * 2^m := by
      rw [hd, show 2*m = m+m by omega, pow_add, pow_add, pow_add]
      ring
    omega
  calc
    K ≤ 2^(b+1) := hkhi.le
    _ ≤ 2^(22*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_mul _ _ _


end Collatz.P.S0115Aux

open Collatz Collatz.P.S0115Aux in
theorem Collatz.P.S0115 : Collatz.S.S0115 := by
  refine ⟨2 ^ 23, ?_⟩
  intro n k hn hcross hstay
  let a := oddCount T n k
  let r := ((Finset.range k).filter
    (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1
  change k ≤ (2 ^ 23) ^ r
  change 3 ^ a < 2 ^ k at hcross
  have hnpos : 0 < n := by omega
  have hk : 0 < k := by
    by_contra! hk
    have hk0 : k = 0 := by omega
    subst k
    simp [a, oddCount] at hcross
  have hheight : n < k ^ 15 := by
    by_contra! hsize
    obtain ⟨i, hik, hi⟩ := Collatz.P.S0008 n k hn hk hsize hcross
    exact (not_lt_of_ge (hstay i hik)) hi
  have hproduct : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a :=
    Collatz.P.S0007 n k hnpos hstay
  have hapos : 0 < a := by
    by_contra! ha
    have hzero : a = 0 := by omega
    simp only [hzero, pow_zero, mul_one] at hcross hproduct
    exact (not_lt_of_ge hproduct) hcross
  have hpowers : 2 ^ k * n ^ a ≤ (4 * n) ^ a :=
    hproduct.trans (Nat.pow_le_pow_left (by omega) a)
  rw [mul_pow] at hpowers
  have hlength : k ≤ 2 * a := by
    have hfour : 2 ^ k ≤ 4 ^ a := le_of_mul_le_mul_right hpowers (pow_pos hnpos a)
    have hpow : 2 ^ k ≤ 2 ^ (2 * a) := by
      rw [pow_mul]
      exact hfour
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hr : 0 < r := by simp [r]
  have hbudget : 2 ^ a ≤ (n + 1) ^ (2 ^ r) := Collatz.P.S0114 n k
  have ha_bound := height_bound hr hapos hlength hheight hbudget
  have htwo : 2 ≤ 2 ^ r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  calc
    k ≤ 2 * a := hlength
    _ ≤ 2 ^ r * (2 ^ 22) ^ r := Nat.mul_le_mul htwo ha_bound
    _ = (2 ^ 23) ^ r := by rw [← mul_pow]; norm_num
