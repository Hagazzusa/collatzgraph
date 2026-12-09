import Collatz.S.S0112
import Collatz.Known.Sol.T003

namespace Collatz.P.S0112Aux

private theorem correction_bound (x : ℕ) (p : ℕ) : Loop.corr x p ≤ 4 ^ p := by
  induction p with
  | zero => simp [Loop.corr]
  | succ p ih =>
    have htwo : (2 : ℕ)^p ≤ 4^p := Nat.pow_le_pow_left (by decide) p
    rw [Loop.corr, pow_succ]
    split <;> omega

end Collatz.P.S0112Aux

theorem Collatz.P.S0112 : Collatz.S.S0112 := by
  rintro ⟨C, hC⟩ hden m
  refine ⟨4 ^ (2 * C ^ m), ?_⟩
  intro x p hx hp hcycle hm
  have hk := hC x p hx hp hcycle
  rw [hm] at hk
  have hd : ¬ 8 * Collatz.oddCount Collatz.T x p ≤ 5 * p := by
    intro h
    rcases hden x p (by omega) hp hcycle h with h | h <;> omega
  have hperiod : p ≤ 2 * C ^ m := by omega
  obtain ⟨hlt, heq⟩ := (Collatz.Loop.T003_proved.2 x p (by omega) hp).mp hcycle
  have hdif : 1 ≤ 2 ^ p - 3 ^ Collatz.oddCount Collatz.T x p := by omega
  calc
    x = x * 1 := (Nat.mul_one _).symm
    _ ≤ x * (2 ^ p - 3 ^ Collatz.oddCount Collatz.T x p) := Nat.mul_le_mul_left _ hdif
    _ = Collatz.Loop.corr x p := heq
    _ ≤ 4 ^ p := Collatz.P.S0112Aux.correction_bound x p
    _ ≤ 4 ^ (2 * C ^ m) := Nat.pow_le_pow_right (by decide) hperiod
