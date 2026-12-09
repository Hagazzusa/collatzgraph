import Collatz.S.S0117
import Collatz.P.S0070
import Collatz.P.S0051
import Collatz.P.S0114

namespace Collatz.P.S0117Aux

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

private theorem odd_step (x : ℕ) (hx : x % 2 = 1) :
    2 * (T x + 1) = 3 * (x + 1) := by
  simp [T, hx]
  omega

private theorem growth (n : ℕ) (k : ℕ) :
    T^[k] n + 1 ≤ (n + 1) * 2 ^ oddCount T n k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply']
    have hp : T^[k] n % 2 = 0 ∨ T^[k] n % 2 = 1 := by omega
    rcases hp with h | h
    · rw [h, Nat.add_zero]
      exact Nat.le_trans (by simp [T, h]; omega) ih
    · rw [h, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.le_trans (by have h' := odd_step (T^[k] n) h; omega)
        (Nat.mul_le_mul_right 2 ih)


private def countSwitch (n k : ℕ) : ℕ :=
  ((Finset.range k).filter fun t => T^[t] n % 2 = 0 ∧ T^[t+1] n % 2 = 1).card

private theorem suffix_switches (n i j : ℕ) (hi : i ≤ j) :
    countSwitch (T^[i] n) (j-i) ≤ countSwitch n j := by
  unfold countSwitch
  apply Finset.card_le_card_of_injOn (fun t => t+i)
  · intro t ht
    obtain ⟨hl, he, ho⟩ := Finset.mem_filter.mp ht
    have hl' := Finset.mem_range.mp hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change t+i < j; omega), ?_, ?_⟩
    · simpa only [Function.iterate_add_apply] using he
    · have hr : t+i+1 = (t+1)+i := by omega
      simpa only [hr, Function.iterate_add_apply T (t+1) i] using ho
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

theorem main : Collatz.S.S0117 := by
  refine ⟨2^67, ?_⟩
  intro n j hn hneg hend
  let a := oddCount T n j
  let r := countSwitch n j + 1
  change j ≤ (2 ^ 67) ^ r
  obtain ⟨i, hi, _, hsmall⟩ := Collatz.P.S0070 n j hn hneg hend
  let y := T^[i] n
  let b := oddCount T y (j-i)
  have hr : 0 < r := Nat.succ_pos _
  have htwo : j ≤ 2*a := by
    have h := Collatz.P.S0051 n j 1 hn (by decide) hend (fun t _ h => by omega)
    have h' : 2^j ≤ (2^2)^a := by simpa [a] using h
    rw [← pow_mul] at h'
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h'
  have ha : 0 < a := by
    by_contra! hz
    have hj : j = 0 := by omega
    simp [hj, oddCount] at hneg
  have hb : 2^b ≤ (y+1)^(2^r) := by
    have hs := suffix_switches n i j hi.le
    calc
      _ ≤ (y+1)^(2^(countSwitch y (j-i)+1)) := Collatz.P.S0114 y (j-i)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right hs 1))
  have last : T^[j-i] y = T^[j] n := by
    dsimp only [y]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
  have hg := growth y (j-i)
  rw [last] at hg
  have hseed : n+1 ≤ (y+1)^(1+2^r) := calc
    _ ≤ T^[j] n + 1 := Nat.add_le_add_right hend _
    _ ≤ (y+1)*2^b := hg
    _ ≤ (y+1)*(y+1)^(2^r) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [pow_add (y+1) 1 (2^r), pow_one]
  have hscale : (1+2^r)*2^r ≤ 2^(3*r) := calc
    _ ≤ 2^(r+1)*2^r := Nat.mul_le_mul_right _ (by rw [pow_succ 2 r]; have := Nat.two_pow_pos r; omega)
    _ = 2^(r+1+r) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 2^a ≤ (y+1)^(2^(3*r)) := calc
    _ ≤ (n+1)^(2^r) := Collatz.P.S0114 n j
    _ ≤ ((y+1)^(1+2^r))^(2^r) := Nat.pow_le_pow_left hseed _
    _ = (y+1)^((1+2^r)*2^r) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hscale
  have hA := height_bound (by omega : 0 < 3*r) ha htwo hsmall ht
  calc
    j ≤ 2 * a := htwo
    _ ≤ 2 * (2^22)^(3*r) := Nat.mul_le_mul_left 2 hA
    _ = 2^(1+22*(3*r)) := by rw [← pow_mul, pow_add, pow_one]
    _ ≤ 2^(67*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_mul _ _ _

end Collatz.P.S0117Aux

theorem Collatz.P.S0117 : Collatz.S.S0117 := Collatz.P.S0117Aux.main
