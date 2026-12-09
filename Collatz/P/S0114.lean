import Collatz.S.S0114

namespace Collatz.P.S0114Aux

private theorem xadd (n i j : ℕ) : T^[i + j] n = T^[j] (T^[i] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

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

private theorem run_pow (n : ℕ) (r : ℕ) (ho : ∀ j < r, T^[j] n % 2 = 1) :
    2 ^ r * (T^[r] n + 1) = 3 ^ r * (n + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he := ih (fun j hj => ho j (by omega))
    have hs := odd_step (T^[r] n) (ho r (by omega))
    rw [Function.iterate_succ_apply', Nat.pow_succ, Nat.pow_succ]
    calc
      _ = 2 ^ r * (2 * (T (T^[r] n) + 1)) := by ac_rfl
      _ = 3 * (2 ^ r * (T^[r] n + 1)) := by rw [hs]; ac_rfl
      _ = _ := by rw [he]; ac_rfl

private theorem run_bound (n : ℕ) (r : ℕ) (ho : ∀ j < r, T^[j] n % 2 = 1) :
    2 ^ r ≤ n + 1 := by
  have hdiv : 2 ^ r ∣ 3 ^ r * (n + 1) := ⟨T^[r] n + 1, (run_pow n r ho).symm⟩
  have hcop : Nat.Coprime (2 ^ r) (3 ^ r) := by
    exact Nat.Coprime.pow r r (by decide : Nat.Coprime 2 3)
  exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdiv)

private theorem odd_suffix_count (n i r : ℕ)
    (ho : ∀ j < r, T^[i + j] n % 2 = 1) :
    oddCount T n (i + r) = oddCount T n i + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, oddCount, ho r (by omega), ih (fun j hj => ho j (by omega))]
    omega

private theorem suffix_cut (n k : ℕ) (hk : T^[k] n % 2 = 1) :
    ∃ i ≤ k, (∀ j, i ≤ j → j ≤ k → T^[j] n % 2 = 1) ∧
      (0 < i → T^[i-1] n % 2 = 0) := by
  classical
  let P (i : ℕ) := ∀ j, i ≤ j → j ≤ k → T^[j] n % 2 = 1
  have hPk : P k := by
    intro j h₁ h₂
    rwa [Nat.le_antisymm h₂ h₁]
  have hex : ∃ i, P i := ⟨k, hPk⟩
  let i := Nat.find hex
  have hi : P i := Nat.find_spec hex
  refine ⟨i, Nat.find_min' hex hPk, hi, ?_⟩
  intro hip
  by_cases he : T^[i-1] n % 2 = 0
  · exact he
  exfalso
  have ho : T^[i-1] n % 2 = 1 := by omega
  have hp : P (i-1) := by
    intro j hj₁ hj₂
    by_cases hj : i ≤ j
    · exact hi j hj hj₂
    · rwa [show j = i-1 by omega]
  exact (Nat.not_lt.mpr (Nat.find_min' hex hp)) (by change i-1 < i; omega)

private def switches (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card

private theorem switches_mono (n : ℕ) {i k : ℕ} (h : i ≤ k) :
    switches n i ≤ switches n k := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem switches_succ (n i : ℕ) (he : T^[i] n % 2 = 0)
    (ho : T^[i + 1] n % 2 = 1) : switches n (i+1) = switches n i + 1 := by
  have hrange : Finset.range (i+1) = insert i (Finset.range i) := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  unfold switches
  rw [hrange, Finset.filter_insert, ite_eq_left ⟨he, ho⟩]
  rw [Finset.card_insert_of_notMem]
  intro hm
  exact Nat.lt_irrefl i (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

private theorem exp_mono (n : ℕ) {u v : ℕ} (h : u ≤ v) :
    (n + 1) ^ (2 ^ u) ≤ (n + 1) ^ (2 ^ v) :=
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) h)

/-- A trailing odd run can at most square the budget at its start. The
    switch into that run accounts for the square unless the run starts at zero. -/
private theorem budget (n k : ℕ) :
    (n + 1) * 2 ^ oddCount T n k ≤ (n + 1) ^ (2 ^ (switches n k + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ p ih =>
    cases p with
    | zero =>
      simp only [oddCount, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_trans (show n + 1 ≤ (n + 1) ^ 2 by
          rw [Nat.pow_two]
          exact Nat.le_mul_of_pos_left _ (by omega))
        (exp_mono n (show 1 ≤ switches n 0 + 1 by omega))
    | succ k =>
      by_cases he : T^[k] n % 2 = 0
      · rw [oddCount, he, Nat.add_zero]
        exact Nat.le_trans (ih k (by omega))
          (exp_mono n (Nat.add_le_add_right (switches_mono n (by omega : k ≤ k+1)) 1))
      · have hk : T^[k] n % 2 = 1 := by omega
        obtain ⟨i, hik, hall, hprev⟩ := suffix_cut n k hk
        let r := k + 1 - i
        have hir : i + r = k+1 := by dsimp [r]; omega
        have hor : ∀ j < r, T^[i + j] n % 2 = 1 := by
          intro j hj
          exact hall (i+j) (by omega) (by omega)
        have hcount := odd_suffix_count n i r hor
        rw [hir] at hcount
        rw [hcount, Nat.pow_add]
        have hr := run_bound (T^[i] n) r (fun j hj => by rw [← xadd]; exact hor j hj)
        have hsq : (n+1) * (2 ^ oddCount T n i * 2 ^ r) ≤
            ((n+1) * 2 ^ oddCount T n i) ^ 2 := calc
          _ ≤ (n+1) * (2 ^ oddCount T n i * ((n+1) * 2 ^ oddCount T n i)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans hr (growth n i)))
          _ = _ := by rw [Nat.pow_two]; ac_rfl
        apply Nat.le_trans hsq
        cases i with
        | zero =>
          simp only [oddCount, Nat.pow_zero, Nat.mul_one]
          exact exp_mono n (show 1 ≤ switches n (k+1) + 1 by omega)
        | succ s =>
          have hs : T^[s] n % 2 = 0 := by simpa using hprev (by omega : 0 < s+1)
          have hswitch := switches_succ n s hs (hall (s+1) (Nat.le_refl _) hik)
          have hms := switches_mono n (by omega : s+1 ≤ k+1)
          rw [hswitch] at hms
          rw [oddCount, hs, Nat.add_zero]
          calc
            _ ≤ ((n+1) ^ (2 ^ (switches n s + 1))) ^ 2 :=
              Nat.pow_le_pow_left (ih s (by omega)) 2
            _ = (n+1) ^ (2 ^ (switches n s + 1 + 1)) := by
              rw [← Nat.pow_mul, Nat.pow_succ 2 (switches n s + 1)]
            _ ≤ _ := exp_mono n (by omega)

theorem main : Collatz.S.S0114 := by
  intro n k
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < n+1)) (budget n k)

end Collatz.P.S0114Aux

theorem Collatz.P.S0114 : Collatz.S.S0114 := Collatz.P.S0114Aux.main
