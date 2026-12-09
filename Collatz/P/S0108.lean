import Collatz.S.S0108
import Collatz.P.S0114
import Collatz.P.S0004
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Collatz.P.S0108Aux

open Finset

private theorem sum_range_shift_of_periodic (g : ℕ → ℕ) {p : ℕ}
    (hg : ∀ i, g (i + p) = g i) : ∀ r, ∑ i ∈ range p, g (r+i) = ∑ i ∈ range p, g i := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    obtain ⟨p', rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    rw [sum_range_succ, sum_range_succ']
    have hidx (i : ℕ) : r+1+i = r+(i+1) := by omega
    simp only [hidx, hg, Nat.add_zero]

private def switches (x p : ℕ) : ℕ := ((Finset.range p).filter
  fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1).card

private theorem switches_rotate {x p : ℕ} (h : T^[p] x = x) (r : ℕ) :
    switches (T^[r] x) p = switches x p := by
  let g : ℕ → ℕ := fun i => if T^[i] x % 2 = 0 ∧ T^[i+1] x % 2 = 1 then 1 else 0
  have step (i : ℕ) : T^[i+p] x = T^[i] x := by rw [Function.iterate_add_apply, h]
  have hg (i : ℕ) : g (i+p) = g i := by
    have hnext : T^[i+p+1] x = T^[i+1] x := by
      rw [show i+p+1 = (i+1)+p by omega, step]
    simp only [g, hnext, step]
  have hs := sum_range_shift_of_periodic g hg r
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

private theorem switches_succ (x k : ℕ) (he : T^[k] x % 2 = 0)
    (ho : T^[k + 1] x % 2 = 1) : switches x (k+1) = switches x k + 1 := by
  have hrange : Finset.range (k+1) = insert k (Finset.range k) := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  unfold switches
  rw [hrange, Finset.filter_insert, ite_eq_left ⟨he, ho⟩]
  rw [Finset.card_insert_of_notMem]
  intro hm
  exact Nat.lt_irrefl k (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

theorem main : Collatz.S.S0108 := by
  intro x p hx hp hper
  have hmod (j : ℕ) : T^[j] x = T^[j%p] x := by
    conv_lhs => rw [← Nat.mod_add_div j p, Function.iterate_add_apply, S0004AuxB.iter_period' hper]
  let values := (Finset.range p).image (fun i => T^[i] x)
  have hxmem : x ∈ values := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
  have hne : values.Nonempty := ⟨x, hxmem⟩
  let y := values.min' hne
  have hymem : y ∈ values := Finset.min'_mem values hne
  obtain ⟨i, _, hiy⟩ := Finset.mem_image.mp hymem
  have hmin (j : ℕ) : y ≤ T^[j] x := by
    rw [hmod]
    exact Finset.min'_le values _
      (Finset.mem_image.mpr ⟨j%p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)
  have hle : y ≤ x := Finset.min'_le values _ hxmem
  have horb (j : ℕ) : T^[j] y = T^[j+i] x := by rw [← hiy, Function.iterate_add_apply]
  have hyper : T^[p] y = y := by
    rw [horb, Nat.add_comm p i, Function.iterate_add_apply, hper, hiy]
  have hymin (j : ℕ) : y ≤ T^[j] y := by rw [horb]; exact hmin _
  have hypos : 0 < y := by
    rw [← hiy]
    exact S0004AuxB.iter_pos' (by omega : 0 < x) i
  have hodd : oddCount T y p = oddCount T x p := by
    have h₁ := S0004AuxB.oddCount_add' x i p
    have h₂ := S0004AuxB.oddCount_add' x p i
    rw [hiy] at h₁
    rw [hper, Nat.add_comm p i] at h₂
    omega
  have hsw : switches y p = switches x p := by rw [← hiy, switches_rotate hper]
  obtain ⟨k, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
  have hlast : T^[k] y % 2 = 0 := by
    by_contra he
    have hstep := S0004AuxA.two_T_odd (show T^[k] y % 2 = 1 by omega)
    have hend : T (T^[k] y) = y := by
      simpa only [Function.iterate_succ_apply'] using hyper
    rw [hend] at hstep
    have hminLast := hymin k
    omega
  have hstart : y % 2 = 1 := by
    by_contra ho
    have hstep := S0004AuxA.two_T_even (show y % 2 = 0 by omega)
    have hminNext : y ≤ T y := by simpa using hymin 1
    omega
  have ht := Collatz.P.S0114 y k
  change 2 ^ oddCount T y k ≤ (y+1) ^ (2 ^ (switches y k + 1)) at ht
  have hcut : oddCount T y (k+1) = oddCount T y k := by rw [oddCount, hlast, Nat.add_zero]
  have hcutSwitch := switches_succ y k hlast (by rwa [hyper])
  rw [← hcut, hodd, ← hcutSwitch, hsw] at ht
  exact Nat.le_trans ht (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) _)

end Collatz.P.S0108Aux

theorem Collatz.P.S0108 : Collatz.S.S0108 := Collatz.P.S0108Aux.main
