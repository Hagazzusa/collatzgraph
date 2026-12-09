import Collatz.S.S0122
import Collatz.P.S0004
import Collatz.P.S0022
import Collatz.P.S0070
import Collatz.P.S0114
import Collatz.Known.Sol.T003

open scoped BigOperators

namespace Collatz.P

private def switches (x p : ℕ) : ℕ :=
  ((Finset.range p).filter
    (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

private def indicator (z : ℕ) : ℕ :=
  if z % 2 = 0 ∧ T z % 2 = 1 then 1 else 0

private theorem switches_eq_sum (x p : ℕ) :
    switches x p = ∑ i ∈ Finset.range p, indicator (T^[i] x) := by
  simp only [switches, indicator, Finset.card_eq_sum_ones, Finset.sum_filter,
    Function.iterate_succ_apply']

private theorem shifted_period {x p : ℕ} (hper : T^[p] x = x) (i : ℕ) :
    T^[p] (T^[i] x) = T^[i] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm p i, Function.iterate_add_apply, hper]

private theorem switches_step {x p : ℕ} (hper : T^[p] x = x) :
    switches (T x) p = switches x p := by
  rw [switches_eq_sum, switches_eq_sum]
  have hshift : (∑ i ∈ Finset.range p, indicator (T^[i] (T x))) =
      ∑ i ∈ Finset.range p, indicator (T^[i + 1] x) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Function.iterate_succ_apply]
  rw [hshift]
  have hfirst := Finset.sum_range_succ' (fun i => indicator (T^[i] x)) p
  have hlast := Finset.sum_range_succ (fun i => indicator (T^[i] x)) p
  simp only [Function.iterate_zero_apply] at hfirst
  rw [hper] at hlast
  omega

private theorem switches_rotate {x p : ℕ} (hper : T^[p] x = x) (i : ℕ) :
    switches (T^[i] x) p = switches x p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (switches_step (shifted_period hper i)).trans ih

private theorem at_mod_period {x p : ℕ} (hper : T^[p] x = x) (j : ℕ) :
    T^[j] x = T^[j % p] x := by
  calc
    T^[j] x = T^[j % p + p * (j / p)] x :=
      congrArg (fun h => T^[h] x) (Nat.mod_add_div j p).symm
    _ = T^[j % p] x := by rw [Function.iterate_add_apply, S0004AuxB.iter_period' hper]

private theorem exp_beats_linear (b : ℕ) (hb : 10 ≤ b) :
    60 * (b + 2) < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : 10 ≤ b
    · have hlt := ih h
      rw [Nat.pow_succ]
      omega
    · have he : b + 1 = 10 := by omega
      change 60 * (b + 1 + 2) < 2 ^ (b + 1)
      rw [he]
      decide

private theorem small_odd_count {K p : ℕ} (hK : 0 < K) (hp : p ≤ 2 * K)
    (hpow : 2 ^ K ≤ p ^ 60) : K < 1024 := by
  let b := K.log2
  have hlow : 2 ^ b ≤ K := Nat.log2_self_le hK.ne'
  have hupp : K < 2 ^ (b + 1) := Nat.lt_log2_self
  have htwo : 2 * K < 2 ^ (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega, Nat.pow_succ]
    omega
  have hlt : p ^ 60 < (2 ^ (b + 2)) ^ 60 := Nat.pow_lt_pow_left (hp.trans_lt htwo) (by decide)
  rw [← Nat.pow_mul] at hlt
  have hlinear : K < (b + 2) * 60 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans_lt hlt)
  have hb : b < 10 := by
    by_contra! hb
    have hcontr := exp_beats_linear b hb
    omega
  have hexp : 2 ^ (b + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  exact hupp.trans_le (by simpa using hexp)

theorem S0122 : Collatz.S.S0122 := by
  intro x p hx hp hper
  change 2 ≤ switches x p
  by_contra! hcount
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range p) (fun i => T^[i] x)
    ⟨0, Finset.mem_range.mpr hp⟩
  let y := T^[i] x
  have hiy : i < p := Finset.mem_range.mp hi
  have hyp : T^[p] y = y := shifted_period hper i
  have hypos : 0 < y := S0004AuxB.iter_pos' (by omega) i
  have horig : T^[p - i] y = x := by
    change T^[p - i] (T^[i] x) = x
    rw [← Function.iterate_add_apply, show p - i + i = p by omega, hper]
  have hy : 3 ≤ y := by
    by_contra! h
    have he : y = 1 ∨ y = 2 := by omega
    have hsmall : T^[p - i] y = 1 ∨ T^[p - i] y = 2 := by
      rcases he with h1 | h2
      · rw [h1]
        exact S0004AuxB.iter_one' (p - i)
      · rw [h2, ← (show T 1 = 2 by decide), ← Function.iterate_succ_apply]
        exact S0004AuxB.iter_one' (p - i + 1)
    rw [horig] at hsmall
    omega
  have hymin (j : ℕ) : y ≤ T^[j] y := by
    change T^[i] x ≤ T^[j] (T^[i] x)
    rw [← Function.iterate_add_apply, at_mod_period hper (j + i)]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have hslope := ((Loop.T003_proved.2 y p hypos hp).mp hyp).1
  obtain ⟨j, _, _, hj⟩ := Collatz.P.S0070 y p hypos hslope hyp.ge
  have hysize : y + 1 ≤ p ^ 15 := by have := hymin j; omega
  let K := oddCount T y p
  have hdensity : 5 * p < 8 * K := by
    by_contra! h
    have := Collatz.P.S0004 y p hypos hp hyp h
    omega
  have hpK : p ≤ 2 * K := by omega
  have hK : 0 < K := by omega
  have hm : switches y p < 2 := by
    change switches (T^[i] x) p < 2
    rwa [switches_rotate hper]
  have htel : 2 ^ K ≤ (y + 1) ^ (2 ^ (switches y p + 1)) := Collatz.P.S0114 y p
  have hexp : 2 ^ (switches y p + 1) ≤ 4 :=
    Nat.pow_le_pow_right (by decide) (show switches y p + 1 ≤ 2 by omega)
  have hpow : 2 ^ K ≤ p ^ 60 := calc
    _ ≤ (y + 1) ^ (2 ^ (switches y p + 1)) := htel
    _ ≤ (y + 1) ^ 4 := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ (p ^ 15) ^ 4 := Nat.pow_le_pow_left hysize 4
    _ = p ^ 60 := (Nat.pow_mul p 15 4).symm
  have hKsmall := small_odd_count hK hpK hpow
  obtain ⟨j, _, hj⟩ := Collatz.P.S0022 y p (by omega) (by omega) hslope
  exact (Nat.not_lt.mpr (hymin j)) hj

end Collatz.P
