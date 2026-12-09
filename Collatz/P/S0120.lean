import Collatz.S.S0120
import Collatz.Known.Sol.T003
import Collatz.P.S0020

namespace Collatz.P

open S0020Aux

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

theorem S0120 : Collatz.S.S0120 := by
  intro hsegments
  obtain ⟨C, hC⟩ := hsegments
  refine ⟨(max C 1) ^ 2, ?_⟩
  intro x p hx hp hper
  have hxpos : 0 < x := by omega
  have hslope := ((Loop.T003_proved.2 x p hxpos hp).mp hper).1
  let m := ((Finset.range p).filter
    fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1).card
  change oddCount T x p ≤ ((max C 1) ^ 2) ^ m
  have hm : 0 < m := cycle_run_count_pos hxpos hp hper
  have hbound : p ≤ C ^ (m + 1) := hC x p hxpos hslope hper.ge
  have hodd : ∀ t : ℕ, oddCount T x t ≤ t := by
    intro t
    induction t with
    | zero => simp [oddCount]
    | succ t ih =>
      have hparity := Nat.mod_lt (T^[t] x) (by decide : 0 < 2)
      simp only [oddCount]
      omega
  calc
    oddCount T x p ≤ p := hodd p
    _ ≤ C ^ (m + 1) := hbound
    _ ≤ (max C 1) ^ (m + 1) := Nat.pow_le_pow_left (le_max_left C 1) _
    _ ≤ (max C 1) ^ (2 * m) :=
      Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_right C 1)) (by omega)
    _ = ((max C 1) ^ 2) ^ m := pow_mul _ _ _

end Collatz.P
