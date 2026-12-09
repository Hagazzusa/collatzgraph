import Collatz.S.S0121
import Collatz.P.S0020
import Collatz.P.S0004
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004

namespace Collatz.P.S0121Aux

open S0020Aux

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

private theorem cycle_run_count_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : T^[p] n = n) :
    0 < ((Finset.range p).filter
      fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card := by
  have hshortcut : collatzShortcut^[p] n = n := by
    simpa only [shortcut_eq_T] using hper
  obtain ⟨i, he, ho⟩ := CollatzMCycles.exists_even_odd hn hp hshortcut
  have hnext : collatzShortcut^[i % p + 1] n = collatzShortcut^[i + 1] n := by
    rw [CollatzMCycles.iterate_mod_period hshortcut (i % p + 1),
      CollatzMCycles.iterate_mod_period hshortcut (i + 1), Nat.mod_add_mod]
  rw [CollatzMCycles.iterate_mod_period hshortcut i] at he
  rw [← hnext] at ho
  apply Finset.card_pos.mpr
  refine ⟨i % p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt i hp), ?_⟩⟩
  simpa only [shortcut_eq_T, Nat.even_iff, Nat.odd_iff] using And.intro he ho

private def switches (x p : ℕ) := ((Finset.range p).filter
  fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1).card

private theorem switches_rotate {x p : ℕ} (h : T^[p] x = x) (r : ℕ) :
    switches (T^[r] x) p = switches x p := by
  let g : ℕ → ℕ := fun i => if T^[i] x % 2 = 0 ∧ T^[i+1] x % 2 = 1 then 1 else 0
  have hg (i : ℕ) : g (i+p) = g i := by
    have step (j : ℕ) : T^[j+p] x = T^[j] x := by rw [Function.iterate_add_apply, h]
    have hnext : T^[i+p+1] x = T^[i+1] x := by
      rw [show i+p+1 = (i+1)+p by omega, step]
    simp only [g, hnext, step]
  have hs := CollatzMCycles.sum_range_shift_of_periodic g hg r
  unfold switches
  rw [Finset.card_filter, Finset.card_filter]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  have hfirst : T^[r+i] x = T^[i] (T^[r] x) := by
    rw [Nat.add_comm r i, Function.iterate_add_apply]
  have hnext : T^[r+i+1] x = T^[i+1] (T^[r] x) := by
    rw [show r+i+1 = (i+1)+r by omega, Function.iterate_add_apply]
  simp only [g, hfirst, hnext]

end Collatz.P.S0121Aux

theorem Collatz.P.S0121 : Collatz.S.S0121 := by
  intro hdip htel
  refine ⟨2^22, ?_⟩
  intro x p hx hp hcyc
  have hslope := ((Collatz.Loop.T003_proved.2 x p (by omega) hp).mp hcyc).1
  obtain ⟨i, hi, _, hylt⟩ := hdip x p (by omega) hslope hcyc.ge
  let y := Collatz.T^[i] x
  have hys : Collatz.P.S0020Aux.collatzShortcut^[p] x = x := by
    simpa only [Collatz.P.S0020Aux.shortcut_eq_T] using hcyc
  have hy : 3 ≤ y := by
    simpa only [y, Collatz.P.S0020Aux.shortcut_eq_T] using
      Collatz.P.S0020Aux.CollatzMCycles.three_le_iterate (by omega : 2 < x) hp hys i
  have hycyc : Collatz.T^[p] y = y := by
    dsimp [y]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
  have hodd : Collatz.oddCount Collatz.T y p = Collatz.oddCount Collatz.T x p := by
    have h₁ := Collatz.Loop.oddCount_add x i p
    have h₂ := Collatz.Loop.oddCount_add x p i
    rw [hcyc, Nat.add_comm p i] at h₂
    dsimp [y]
    omega
  have hsw := Collatz.P.S0121Aux.switches_rotate hcyc i
  have ht := htel y p hy hp hycyc
  change 2 ^ (Collatz.oddCount Collatz.T y p) ≤ (y+1)^(2^Collatz.P.S0121Aux.switches y p) at ht
  rw [hodd, show Collatz.P.S0121Aux.switches y p = _ from hsw] at ht
  have hd : ¬ 8 * Collatz.oddCount Collatz.T x p ≤ 5*p := by
    intro h
    rcases Collatz.P.S0004 x p (by omega) hp hcyc h with e | e <;> omega
  have hm := Collatz.P.S0121Aux.cycle_run_count_pos (by omega : 0 < x) hp hcyc
  exact Collatz.P.S0121Aux.height_bound hm (by omega) (by omega) hylt ht
