import Collatz.S.S0022
import Collatz.P.S0041
import Collatz.P.S0046
import Collatz.Known.Sol2

/-!
S0022 bounded descent certificate. SWAR invariants, Terras cover, and its
preorder proof data are adapted from Cnoru's Apache-2.0 submission:
https://github.com/collatzgraph/collatzgraph/pull/158
This version splits each surviving depth-16 residue twice more, prunes at
each new level, and partitions each surviving leaf by its quotient modulo nine.
Each depth-18 leaf is checked in a block of 4096 packed lanes.
-/
namespace Collatz.P.S0022Aux

open Collatz

/-! ### Section 1: Basic `T` and Single-Lane Arithmetic Lemmas -/

private theorem T_zero : T 0 = 0 := by
  unfold T; rfl

private theorem T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [if_pos h]

private theorem T_odd {x : ℕ} (h : x % 2 ≠ 0) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [if_neg h]

private theorem T_iter_zero : ∀ m, T^[m] 0 = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', T_iter_zero m, T_zero]

private theorem T_le_three_halves (x : ℕ) : 2 * T x ≤ 3 * x + 1 := by
  unfold T; split_ifs <;> omega

private theorem T_lt_three_mul {x M : ℕ} (hx : x < 2 * M) : T x < 3 * M := by
  have := T_le_three_halves x; omega

private theorem T_lt_63_of_lt_62 {x : ℕ} (hx : x < 2 ^ 62) : T x < 2 ^ 63 := by
  have h1 : x < 2 * 2 ^ 61 := by omega
  have h2 := T_lt_three_mul h1
  omega

private theorem T_iter_lt_mul : ∀ m {x M : ℕ}, x < 2 ^ m * M → T^[m] x < 3 ^ m * M
  | 0, _, _, hx => by simpa using hx
  | m + 1, x, M, hx => by
      rw [Function.iterate_succ_apply']
      have h1 : x < 2 ^ m * (2 * M) := by
        have heq : 2 ^ (m + 1) * M = 2 ^ m * (2 * M) := by rw [Nat.pow_succ]; ring
        omega
      have h2 : T^[m] x < 2 * (3 ^ m * M) := by
        have hlt := T_iter_lt_mul m h1
        have heq : 3 ^ m * (2 * M) = 2 * (3 ^ m * M) := by ring
        omega
      have h3 := T_lt_three_mul h2
      have heq : 3 * (3 ^ m * M) = 3 ^ (m + 1) * M := by rw [Nat.pow_succ]; ring
      omega

private theorem T_iter_lt_63_of_lt_55 {x : ℕ} (hx : x < 2 ^ 55) {m : ℕ} (hm : m ≤ 12) :
    T^[m] x < 2 ^ 63 := by
  have hx' : x < 2 ^ m * 2 ^ (55 - m) := by
    rw [← Nat.pow_add, show m + (55 - m) = 55 by omega]; exact hx
  have hlt := T_iter_lt_mul m hx'
  have hsplit : 2 ^ (55 - m) = 2 ^ (12 - m) * 2 ^ 43 := by
    rw [← Nat.pow_add, show 12 - m + 43 = 55 - m by omega]
  have hle1 : 2 ^ (12 - m) ≤ 3 ^ (12 - m) := Nat.pow_le_pow_left (by decide) _
  have h3 : 3 ^ m * 3 ^ (12 - m) = 3 ^ 12 := by
    rw [← Nat.pow_add, show m + (12 - m) = 12 by omega]
  have hbound : 3 ^ m * 2 ^ (55 - m) ≤ 3 ^ 12 * 2 ^ 43 := by
    calc 3 ^ m * 2 ^ (55 - m)
        = (3 ^ m * 2 ^ (12 - m)) * 2 ^ 43 := by rw [hsplit]; ring
      _ ≤ (3 ^ m * 3 ^ (12 - m)) * 2 ^ 43 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle1)
      _ = 3 ^ 12 * 2 ^ 43 := by rw [h3]
  have hnum : 3 ^ 12 * 2 ^ 43 < 2 ^ 63 := by decide
  exact lt_trans (lt_of_lt_of_le hlt hbound) hnum

private theorem T_iter_lt_63_of_lt_58 {x : ℕ} (hx : x < 2 ^ 58) {m : ℕ} (hm : m ≤ 6) :
    T^[m] x < 2 ^ 63 := by
  have hx' : x < 2 ^ m * 2 ^ (58 - m) := by
    rw [← Nat.pow_add, show m + (58 - m) = 58 by omega]; exact hx
  have hlt := T_iter_lt_mul m hx'
  have hsplit : 2 ^ (58 - m) = 2 ^ (6 - m) * 2 ^ 52 := by
    rw [← Nat.pow_add, show 6 - m + 52 = 58 - m by omega]
  have hle1 : 2 ^ (6 - m) ≤ 3 ^ (6 - m) := Nat.pow_le_pow_left (by decide) _
  have h3 : 3 ^ m * 3 ^ (6 - m) = 3 ^ 6 := by
    rw [← Nat.pow_add, show m + (6 - m) = 6 by omega]
  have hbound : 3 ^ m * 2 ^ (58 - m) ≤ 3 ^ 6 * 2 ^ 52 := by
    calc 3 ^ m * 2 ^ (58 - m)
        = (3 ^ m * 2 ^ (6 - m)) * 2 ^ 52 := by rw [hsplit]; ring
      _ ≤ (3 ^ m * 3 ^ (6 - m)) * 2 ^ 52 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle1)
      _ = 3 ^ 6 * 2 ^ 52 := by rw [h3]
  have hnum : 3 ^ 6 * 2 ^ 52 < 2 ^ 63 := by decide
  exact lt_trans (lt_of_lt_of_le hlt hbound) hnum

private theorem land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x 1
  simp only [Nat.pow_one] at h
  rw [Nat.land_eq]
  exact h

private theorem swarStep1_lane {x : ℕ} (hx : x < 2 ^ 63) :
    ((x + Nat.land x 1) >>> 1) +
      Nat.land x (Nat.land x 1 * 9223372036854775807) = T x := by
  have hmask : (9223372036854775807 : ℕ) = 2 ^ 63 - 1 := by decide
  rw [hmask, land_one_eq_mod_two, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  by_cases hev : x % 2 = 0
  · rw [hev, T_even hev]
    simp [Nat.land_eq]
  · have h1 : x % 2 = 1 := by omega
    rw [h1, T_odd hev, Nat.one_mul, Nat.land_eq, Nat.and_two_pow_sub_one_of_lt_two_pow hx]
    omega

private theorem swarStep1_lane_even_sum (x : ℕ) : 2 ^ 1 ∣ (x + Nat.land x 1) := by
  rw [land_one_eq_mod_two, Nat.pow_one]
  omega

private theorem testBit_two_pow_exact (n i : ℕ) :
    (2 ^ n).testBit i = decide (i = n) := by
  have h : (2 ^ n : ℕ) = 1 * 2 ^ n := (Nat.one_mul _).symm
  rw [h, Nat.testBit_mul_two_pow]
  by_cases hi : n ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases heq : i = n
    · subst heq; simp
    · have hgt : 0 < i - n := by omega
      have hne : ¬ (i = n) := heq
      simp only [hne, decide_false]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (i - n) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (i - n) := Nat.pow_le_pow_right (by decide) hgt
      have hdiv : 1 / 2 ^ (i - n) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  · have hne : ¬ (i = n) := by omega
    simp [hi, hne]

private theorem land_topBit_eq {d : ℕ} (hd : d < 2 ^ 64) :
    Nat.land d (2 ^ 63) = if 2 ^ 63 ≤ d then 2 ^ 63 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.land_eq, Nat.testBit_and, testBit_two_pow_exact]
  split_ifs with hle
  · rw [testBit_two_pow_exact]
    by_cases hi : i = 63
    · subst hi
      have ht : decide (63 = 63) = true := by decide
      rw [ht, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : d / 2 ^ 63 = 1 := by omega
      rw [hdiv]
      decide
    · have hf : decide (i = 63) = false := decide_eq_false hi
      rw [hf, Bool.and_false]
  · by_cases hi : i = 63
    · subst hi
      have hlt : d < 2 ^ 63 := by omega
      rw [Nat.testBit_lt_two_pow hlt, Bool.false_and]
      simp
    · have hf : decide (i = 63) = false := decide_eq_false hi
      rw [hf, Bool.and_false]
      simp

private theorem drop_lane_active {n x : ℕ} (hn2 : 2 ≤ n) (hn : n < 2 ^ 63) (hx : x < 2 ^ 63) :
    Nat.land ((n - 1 + 2 ^ 63) - x) (2 ^ 63) = if x < n then 2 ^ 63 else 0 := by
  have hd : (n - 1 + 2 ^ 63) - x < 2 ^ 64 := by omega
  rw [land_topBit_eq hd]
  split_ifs <;> omega

private theorem lt_two_pow_55_of_land_mask55 {x : ℕ} (hx : x < 2 ^ 64)
    (hm : Nat.land x (511 * 2 ^ 55) = 0) : x < 2 ^ 55 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h64 : 64 ≤ i
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h64))
  · have h0 : (Nat.land x (511 * 2 ^ 55)).testBit i = false := by rw [hm]; simp
    rw [Nat.land_eq, Nat.testBit_and] at h0
    have hm1 : (511 * 2 ^ 55).testBit i = true := by
      rw [Nat.testBit_mul_two_pow]
      simp only [hi, decide_true, Bool.true_and]
      have hcases : i - 55 = 0 ∨ i - 55 = 1 ∨ i - 55 = 2 ∨
          i - 55 = 3 ∨ i - 55 = 4 ∨ i - 55 = 5 ∨
          i - 55 = 6 ∨ i - 55 = 7 ∨ i - 55 = 8 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    rw [hm1, Bool.and_true] at h0
    exact h0

private theorem lt_two_pow_58_of_land_mask58 {x : ℕ} (hx : x < 2 ^ 64)
    (hm : Nat.land x (63 * 2 ^ 58) = 0) : x < 2 ^ 58 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h64 : 64 ≤ i
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h64))
  · have h0 : (Nat.land x (63 * 2 ^ 58)).testBit i = false := by rw [hm]; simp
    rw [Nat.land_eq, Nat.testBit_and] at h0
    have hm1 : (63 * 2 ^ 58).testBit i = true := by
      rw [Nat.testBit_mul_two_pow]
      simp only [hi, decide_true, Bool.true_and]
      have hcases : i - 58 = 0 ∨ i - 58 = 1 ∨ i - 58 = 2 ∨
          i - 58 = 3 ∨ i - 58 = 4 ∨ i - 58 = 5 := by omega
      rcases hcases with h | h | h | h | h | h <;> rw [h] <;> decide
    rw [hm1, Bool.and_true] at h0
    exact h0

private theorem lt_two_pow_62_of_land_mask62 {x : ℕ} (hx : x < 2 ^ 64)
    (hm : Nat.land x (3 * 2 ^ 62) = 0) : x < 2 ^ 62 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h64 : 64 ≤ i
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h64))
  · have h0 : (Nat.land x (3 * 2 ^ 62)).testBit i = false := by rw [hm]; simp
    rw [Nat.land_eq, Nat.testBit_and] at h0
    have hm1 : (3 * 2 ^ 62).testBit i = true := by
      rw [Nat.testBit_mul_two_pow]
      simp only [hi, decide_true, Bool.true_and]
      have hcases : i - 62 = 0 ∨ i - 62 = 1 := by omega
      rcases hcases with h | h <;> rw [h] <;> decide
    rw [hm1, Bool.and_true] at h0
    exact h0

/-! ### Section 2: Recursive `Pack` Abstraction for `2^k` 64-Bit Lanes -/

/-- `Pack k f X` means `X` stores the `2^k` lane values `f 0, …, f (2^k - 1)` in 64-bit lanes
    (each `< 2^64`). Every SWAR operation lifts lane-wise by a short induction on `k`. -/
private def Pack : ℕ → (ℕ → ℕ) → ℕ → Prop
  | 0, f, X => X = f 0 ∧ f 0 < 2 ^ 64
  | k + 1, f, X =>
      ∃ lo hi, Pack k f lo ∧ Pack k (fun i => f (i + 2 ^ k)) hi ∧
        X = lo + hi * 2 ^ (64 * 2 ^ k)

private theorem Pack.lt_pow : ∀ {k : ℕ} {f : ℕ → ℕ} {X : ℕ}, Pack k f X → X < 2 ^ (64 * 2 ^ k)
  | 0, _, _, ⟨hX, hlt⟩ => by simpa [hX] using hlt
  | k + 1, _, _, ⟨lo, hi, hlo, hhi, hX⟩ => by
      have h1 := hlo.lt_pow
      have h2 := hhi.lt_pow
      set M := 2 ^ (64 * 2 ^ k)
      have hM2 : M * M = 2 ^ (64 * 2 ^ (k + 1)) := by
        dsimp only [M]
        rw [← Nat.pow_add]
        congr 1
        ring
      have hstep : lo + hi * M < (hi + 1) * M := by
        calc lo + hi * M < M + hi * M := Nat.add_lt_add_right h1 _
          _ = (hi + 1) * M := by ring
      have hle : (hi + 1) * M ≤ M * M := Nat.mul_le_mul_right M h2
      rw [hX, ← hM2]
      exact lt_of_lt_of_le hstep hle

private theorem Pack.lane_lt : ∀ {k : ℕ} {f : ℕ → ℕ} {X : ℕ}, Pack k f X → ∀ i < 2 ^ k, f i < 2 ^ 64
  | 0, _, _, ⟨_, hlt⟩, i, hi => by
      have : i = 0 := by omega
      subst this; exact hlt
  | k + 1, _, _, ⟨_, _, hlo, hhi, _⟩, i, hi => by
      by_cases hlt : i < 2 ^ k
      · exact hlo.lane_lt i hlt
      · have hsub : i - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hi; omega
        have heq : i - 2 ^ k + 2 ^ k = i := by omega
        simpa [heq] using hhi.lane_lt (i - 2 ^ k) hsub

private theorem Pack.congr : ∀ {k : ℕ} {f g : ℕ → ℕ} {X : ℕ},
    Pack k f X → (∀ i < 2 ^ k, f i = g i) → Pack k g X
  | 0, _, _, _, ⟨hX, hlt⟩, hfg => by
      have h0 := hfg 0 (by decide)
      exact ⟨h0 ▸ hX, h0 ▸ hlt⟩
  | k + 1, _, _, _, ⟨lo, hi, hlo, hhi, hX⟩, hfg => by
      refine ⟨lo, hi, hlo.congr fun i hi' => hfg i (lt_of_lt_of_le hi' (by rw [Nat.pow_succ]; omega)),
        hhi.congr fun i hi' => hfg (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), hX⟩

private theorem Pack.add : ∀ {k : ℕ} {f g : ℕ → ℕ} {X Y : ℕ}, Pack k f X → Pack k g Y →
    (∀ i < 2 ^ k, f i + g i < 2 ^ 64) → Pack k (fun i => f i + g i) (X + Y)
  | 0, _, _, _, _, ⟨hX, _⟩, ⟨hY, _⟩, hlt =>
      ⟨by dsimp only; rw [hX, hY], by dsimp only; exact hlt 0 (by decide)⟩
  | k + 1, _, _, _, _, ⟨loX, hiX, hloX, hhiX, hX⟩, ⟨loY, hiY, hloY, hhiY, hY⟩, hlt => by
      refine ⟨loX + loY, hiX + hiY,
        hloX.add hloY fun i hi => hlt i (by rw [Nat.pow_succ]; omega),
        hhiX.add hhiY fun i hi => hlt (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX, hY]; ring

private theorem Pack.le : ∀ {k : ℕ} {f g : ℕ → ℕ} {X Y : ℕ}, Pack k f X → Pack k g Y →
    (∀ i < 2 ^ k, f i ≤ g i) → X ≤ Y
  | 0, _, _, _, _, ⟨hX, _⟩, ⟨hY, _⟩, hle => by
      rw [hX, hY]; exact hle 0 (by decide)
  | k + 1, _, _, _, _, ⟨loX, hiX, hloX, hhiX, hX⟩, ⟨loY, hiY, hloY, hhiY, hY⟩, hle => by
      rw [hX, hY]
      exact Nat.add_le_add
        (hloX.le hloY fun i hi => hle i (by rw [Nat.pow_succ]; omega))
        (Nat.mul_le_mul_right _ (hhiX.le hhiY fun i hi => hle (i + 2 ^ k) (by rw [Nat.pow_succ]; omega)))

private theorem Pack.sub : ∀ {k : ℕ} {f g : ℕ → ℕ} {X Y : ℕ}, Pack k f X → Pack k g Y →
    (∀ i < 2 ^ k, g i ≤ f i) → Pack k (fun i => f i - g i) (X - Y)
  | 0, _, _, _, _, ⟨hX, hlt⟩, ⟨hY, _⟩, _ =>
      ⟨by dsimp only; rw [hX, hY], by dsimp only; omega⟩
  | k + 1, _, _, _, _, ⟨loX, hiX, hloX, hhiX, hX⟩, ⟨loY, hiY, hloY, hhiY, hY⟩, hle => by
      have hlo_le : loY ≤ loX :=
        hloY.le hloX fun i hi => hle i (by rw [Nat.pow_succ]; omega)
      have hhi_le : hiY ≤ hiX :=
        hhiY.le hhiX fun i hi => hle (i + 2 ^ k) (by rw [Nat.pow_succ]; omega)
      refine ⟨loX - loY, hiX - hiY,
        hloX.sub hloY fun i hi => hle i (by rw [Nat.pow_succ]; omega),
        hhiX.sub hhiY fun i hi => hle (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX, hY]
      set M := 2 ^ (64 * 2 ^ k)
      apply Nat.sub_eq_of_eq_add
      calc loX + hiX * M
          = ((loX - loY) + loY) + ((hiX - hiY) + hiY) * M := by
              rw [Nat.sub_add_cancel hlo_le, Nat.sub_add_cancel hhi_le]
        _ = (loX - loY) + (hiX - hiY) * M + (loY + hiY * M) := by ring

private theorem Pack.mul_const : ∀ {k : ℕ} {f : ℕ → ℕ} {X c : ℕ}, Pack k f X →
    (∀ i < 2 ^ k, c * f i < 2 ^ 64) → Pack k (fun i => c * f i) (c * X)
  | 0, _, _, _, ⟨hX, _⟩, hlt => ⟨by dsimp only; rw [hX], by dsimp only; exact hlt 0 (by decide)⟩
  | k + 1, _, _, c, ⟨lo, hi, hlo, hhi, hX⟩, hlt => by
      refine ⟨c * lo, c * hi,
        hlo.mul_const fun i hi' => hlt i (by rw [Nat.pow_succ]; omega),
        hhi.mul_const fun i hi' => hlt (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX]; ring

private theorem Pack.mul_const_right : ∀ {k : ℕ} {f : ℕ → ℕ} {X c : ℕ}, Pack k f X →
    (∀ i < 2 ^ k, f i * c < 2 ^ 64) → Pack k (fun i => f i * c) (X * c)
  | 0, _, _, _, ⟨hX, _⟩, hlt => ⟨by dsimp only; rw [hX], by dsimp only; exact hlt 0 (by decide)⟩
  | k + 1, _, _, c, ⟨lo, hi, hlo, hhi, hX⟩, hlt => by
      refine ⟨lo * c, hi * c,
        hlo.mul_const_right fun i hi' => hlt i (by rw [Nat.pow_succ]; omega),
        hhi.mul_const_right fun i hi' => hlt (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [hX]; ring

private theorem land_add_mul_two_pow {sh a1 b1 a2 b2 : ℕ}
    (ha1 : a1 < 2 ^ sh) (ha2 : a2 < 2 ^ sh) :
    Nat.land (a1 + b1 * 2 ^ sh) (a2 + b2 * 2 ^ sh) =
      Nat.land a1 a2 + Nat.land b1 b2 * 2 ^ sh := by
  have ha12 : Nat.land a1 a2 < 2 ^ sh := by rw [Nat.land_eq]; exact Nat.and_lt_two_pow _ ha2
  have h1 : a1 + b1 * 2 ^ sh = 2 ^ sh * b1 + a1 := by ring
  have h2 : a2 + b2 * 2 ^ sh = 2 ^ sh * b2 + a2 := by ring
  have h3 : Nat.land a1 a2 + Nat.land b1 b2 * 2 ^ sh =
      2 ^ sh * Nat.land b1 b2 + Nat.land a1 a2 := by ring
  rw [h1, h2, h3]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.land_eq, Nat.testBit_and, Nat.testBit_two_pow_mul_add b1 ha1,
    Nat.testBit_two_pow_mul_add b2 ha2, Nat.testBit_two_pow_mul_add _ ha12]
  split_ifs <;> rw [Nat.land_eq, Nat.testBit_and]

private theorem Pack.land : ∀ {k : ℕ} {f g : ℕ → ℕ} {X Y : ℕ}, Pack k f X → Pack k g Y →
    Pack k (fun i => Nat.land (f i) (g i)) (Nat.land X Y)
  | 0, _, _, _, _, ⟨hX, _⟩, ⟨hY, hlt⟩ =>
      ⟨by dsimp only; rw [hX, hY], by dsimp only; rw [Nat.land_eq]; exact Nat.and_lt_two_pow _ hlt⟩
  | k + 1, _, _, _, _, ⟨loX, hiX, hloX, hhiX, hX⟩, ⟨loY, hiY, hloY, hhiY, hY⟩ => by
      refine ⟨Nat.land loX loY, Nat.land hiX hiY, hloX.land hloY, hhiX.land hhiY, ?_⟩
      rw [hX, hY]
      exact land_add_mul_two_pow hloX.lt_pow hloY.lt_pow

private theorem Pack.shiftLeft_small {k X s : ℕ} {f : ℕ → ℕ} (hX : Pack k f X)
    (hlt : ∀ i < 2 ^ k, f i * 2 ^ s < 2 ^ 64) :
    Pack k (fun i => f i <<< s) (X <<< s) := by
  rw [Nat.shiftLeft_eq]
  exact (hX.mul_const_right hlt).congr fun i _ => (Nat.shiftLeft_eq _ _).symm

private theorem Pack.dvd_two_pow : ∀ {k : ℕ} {f : ℕ → ℕ} {X s : ℕ}, Pack k f X → s ≤ 64 →
    (∀ i < 2 ^ k, 2 ^ s ∣ f i) → 2 ^ s ∣ X
  | 0, _, _, _, ⟨hX, _⟩, _, hdvd => hX ▸ hdvd 0 (by decide)
  | k + 1, _, _, s, ⟨lo, hi, hlo, _, hX⟩, hs, hdvd => by
      rw [hX]
      have hlo_dvd : 2 ^ s ∣ lo :=
        hlo.dvd_two_pow hs fun i hi' => hdvd i (by rw [Nat.pow_succ]; omega)
      have hpow_le : s ≤ 64 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        nlinarith
      have hM_dvd : 2 ^ s ∣ 2 ^ (64 * 2 ^ k) := Nat.pow_dvd_pow 2 hpow_le
      exact Nat.dvd_add hlo_dvd (dvd_mul_of_dvd_right hM_dvd hi)

private theorem Pack.shiftRight_exact : ∀ {k : ℕ} {f : ℕ → ℕ} {X s : ℕ}, Pack k f X → s ≤ 64 →
    (∀ i < 2 ^ k, 2 ^ s ∣ f i) → Pack k (fun i => f i >>> s) (X >>> s)
  | 0, _, _, s, ⟨hX, hlt⟩, _, _ =>
      ⟨by dsimp only; rw [hX], by dsimp only; exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt⟩
  | k + 1, _, _, s, ⟨lo, hi, hlo, hhi, hX⟩, hs, hdvd => by
      have hhi_dvd : 2 ^ s ∣ hi :=
        hhi.dvd_two_pow hs fun i hi' => hdvd (i + 2 ^ k) (by rw [Nat.pow_succ]; omega)
      obtain ⟨q, hq⟩ := hhi_dvd
      have hhi_sr : hi >>> s = q := by
        rw [Nat.shiftRight_eq_div_pow, hq, Nat.mul_div_right q (Nat.two_pow_pos s)]
      refine ⟨lo >>> s, hi >>> s,
        hlo.shiftRight_exact hs fun i hi' => hdvd i (by rw [Nat.pow_succ]; omega),
        hhi.shiftRight_exact hs fun i hi' => hdvd (i + 2 ^ k) (by rw [Nat.pow_succ]; omega), ?_⟩
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hhi_sr, hX, hq]
      have hrew : lo + 2 ^ s * q * 2 ^ (64 * 2 ^ k) = lo + (q * 2 ^ (64 * 2 ^ k)) * 2 ^ s := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s)]

private theorem Pack.eq_zero_iff : ∀ {k : ℕ} {f : ℕ → ℕ} {X : ℕ},
    Pack k f X → (X = 0 ↔ ∀ i < 2 ^ k, f i = 0)
  | 0, _, _, ⟨hX, _⟩ =>
      ⟨fun h i hi => by
         have hi0 : i = 0 := by omega
         subst hi0; rw [← hX]; exact h,
       fun h => by rw [hX]; exact h 0 (by decide)⟩
  | k + 1, _, _, ⟨lo, hi, hlo, hhi, hX⟩ => by
      have hM : 0 < 2 ^ (64 * 2 ^ k) := Nat.two_pow_pos _
      have hiff : lo + hi * 2 ^ (64 * 2 ^ k) = 0 ↔ lo = 0 ∧ hi = 0 := by
        constructor
        · intro h
          have hlo0 : lo = 0 := by omega
          have hhiM : hi * 2 ^ (64 * 2 ^ k) = 0 := by omega
          exact ⟨hlo0, (Nat.mul_eq_zero.mp hhiM).resolve_right hM.ne'⟩
        · rintro ⟨rfl, rfl⟩; simp
      rw [hX, hiff, hlo.eq_zero_iff, hhi.eq_zero_iff]
      constructor
      · intro ⟨h1, h2⟩ i hi'
        by_cases hlt : i < 2 ^ k
        · exact h1 i hlt
        · have heq : i - 2 ^ k + 2 ^ k = i := by omega
          simpa [heq] using h2 (i - 2 ^ k) (by rw [Nat.pow_succ] at hi'; omega)
      · intro h
        exact ⟨fun i hi' => h i (by rw [Nat.pow_succ]; omega),
               fun i hi' => h (i + 2 ^ k) (by rw [Nat.pow_succ]; omega)⟩

/-! ### Section 3: Doubling Table Constructor `mkTables` -/

/-- One doubling step for `(ones_k, ramp_k, 64 * 2^k) ↦ (ones_{k+1}, ramp_{k+1}, 64 * 2^{k+1})`. -/
private def stepTbl (k : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let o := t.1
  let r := t.2.1
  let sh := t.2.2
  (o + (o <<< sh), r + ((r + ((1 <<< k) * o)) <<< sh), sh + sh)

private theorem stepTbl_sound {k : ℕ} {t : ℕ × ℕ × ℕ} (hk : k + 1 ≤ 63)
    (hsh : t.2.2 = 64 * 2 ^ k) (ho : Pack k (fun _ => 1) t.1) (hr : Pack k (fun i => i) t.2.1) :
    let t' := stepTbl k t
    t'.2.2 = 64 * 2 ^ (k + 1) ∧ Pack (k + 1) (fun _ => 1) t'.1 ∧ Pack (k + 1) (fun i => i) t'.2.1 := by
  dsimp only [stepTbl]
  set o := t.1
  set r := t.2.1
  set sh := t.2.2
  have hsh' : sh + sh = 64 * 2 ^ (k + 1) := by rw [hsh, Nat.pow_succ]; ring
  have ho' : Pack (k + 1) (fun _ => 1) (o + (o <<< sh)) :=
    ⟨o, o, ho, ho, by rw [Nat.shiftLeft_eq, hsh]⟩
  have h1sh : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h2k_lt : 2 ^ (k + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmul : Pack k (fun _ => 2 ^ k) ((1 <<< k) * o) := by
    rw [h1sh]
    exact (ho.mul_const fun _ _ => by rw [Nat.mul_one]; rw [Nat.pow_succ] at h2k_lt; omega).congr
      fun _ _ => Nat.mul_one _
  have hrhi : Pack k (fun i => i + 2 ^ k) (r + (1 <<< k) * o) :=
    hr.add hmul fun i hi => by rw [Nat.pow_succ] at h2k_lt; omega
  have hr' : Pack (k + 1) (fun i => i) (r + ((r + (1 <<< k) * o) <<< sh)) :=
    ⟨r, r + (1 <<< k) * o, hr, hrhi, by rw [Nat.shiftLeft_eq, hsh]⟩
  exact ⟨hsh', ho', hr'⟩

/-- Computes `(ones_k, ramp_k, 64 * 2^k)` in `k` doublings (zero `Nat.pow`, zero `Nat.div`). -/
private def mkTables : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 64)
  | k + 1 => stepTbl k (mkTables k)

private theorem mkTables_sound : ∀ k, k ≤ 63 →
    let t := mkTables k
    t.2.2 = 64 * 2 ^ k ∧ Pack k (fun _ => 1) t.1 ∧ Pack k (fun i => i) t.2.1
  | 0, _ => ⟨rfl, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩
  | k + 1, hk => by
      obtain ⟨hsh, ho, hr⟩ := mkTables_sound k (by omega)
      exact stepTbl_sound hk hsh ho hr

/-! ### Section 4: Zero-Split SWAR Parallel Collatz Stepper (`swarStep12` / `swarStep6` / `swarStep1`) -/

@[inline] private def swarStep1 (mo X : ℕ) : ℕ :=
  let ob := Nat.land X mo
  let xo := Nat.land X (ob * 9223372036854775807)
  ((X + ob) >>> 1) + xo

private def swarStep6 (mo X : ℕ) : ℕ :=
  let X := swarStep1 mo X
  let X := swarStep1 mo X
  let X := swarStep1 mo X
  let X := swarStep1 mo X
  let X := swarStep1 mo X
  swarStep1 mo X

private def swarStep12 (mo X : ℕ) : ℕ :=
  swarStep6 mo (swarStep6 mo X)

private theorem swarStep1_sound {k mo X : ℕ} {xFn : ℕ → ℕ}
    (hmo : Pack k (fun _ => 1) mo) (hX : Pack k xFn X)
    (hlt : ∀ i < 2 ^ k, xFn i < 2 ^ 63) :
    Pack k (fun i => T (xFn i)) (swarStep1 mo X) := by
  dsimp only [swarStep1]
  have hob : Pack k (fun i => Nat.land (xFn i) 1) (Nat.land X mo) := hX.land hmo
  have hob_le1 : ∀ i < 2 ^ k, Nat.land (xFn i) 1 ≤ 1 := fun i _ => by
    rw [land_one_eq_mod_two]; omega
  have hmask : Pack k (fun i => Nat.land (xFn i) 1 * 9223372036854775807)
      (Nat.land X mo * 9223372036854775807) :=
    hob.mul_const_right fun i hi => by
      have h1 := hob_le1 i hi
      have hlt64 : 9223372036854775807 < 2 ^ 64 := by decide
      calc Nat.land (xFn i) 1 * 9223372036854775807
          ≤ 1 * 9223372036854775807 := Nat.mul_le_mul_right _ h1
        _ < 2 ^ 64 := by omega
  have hxo : Pack k (fun i => Nat.land (xFn i) (Nat.land (xFn i) 1 * 9223372036854775807))
      (Nat.land X (Nat.land X mo * 9223372036854775807)) := hX.land hmask
  have hsum : Pack k (fun i => xFn i + Nat.land (xFn i) 1) (X + Nat.land X mo) :=
    hX.add hob fun i hi => by have := hlt i hi; have := hob_le1 i hi; omega
  have hhalf : Pack k (fun i => (xFn i + Nat.land (xFn i) 1) >>> 1) ((X + Nat.land X mo) >>> 1) :=
    hsum.shiftRight_exact (by decide) fun i _ => swarStep1_lane_even_sum (xFn i)
  have hadd : Pack k (fun i => ((xFn i + Nat.land (xFn i) 1) >>> 1) +
        Nat.land (xFn i) (Nat.land (xFn i) 1 * 9223372036854775807))
      (((X + Nat.land X mo) >>> 1) + Nat.land X (Nat.land X mo * 9223372036854775807)) :=
    hhalf.add hxo fun i hi => by
      rw [swarStep1_lane (hlt i hi)]
      have := T_le_three_halves (xFn i)
      have := hlt i hi
      omega
  exact hadd.congr fun i hi => swarStep1_lane (hlt i hi)

private theorem swarStep6_sound {k mo X : ℕ} {xFn : ℕ → ℕ}
    (hmo : Pack k (fun _ => 1) mo) (hX : Pack k xFn X)
    (hb : ∀ i < 2 ^ k, ∀ m < 6, T^[m] (xFn i) < 2 ^ 63) :
    Pack k (fun i => T^[6] (xFn i)) (swarStep6 mo X) := by
  unfold swarStep6
  have s1 : Pack k (fun i => T^[1] (xFn i)) (swarStep1 mo X) :=
    (swarStep1_sound hmo hX fun i hi => hb i hi 0 (by decide)).congr fun i _ => by
      rw [Function.iterate_one]
  have s2 : Pack k (fun i => T^[2] (xFn i)) (swarStep1 mo (swarStep1 mo X)) :=
    (swarStep1_sound hmo s1 fun i hi => hb i hi 1 (by decide)).congr fun i _ =>
      (Function.iterate_succ_apply' T 1 (xFn i)).symm
  have s3 : Pack k (fun i => T^[3] (xFn i)) _ :=
    (swarStep1_sound hmo s2 fun i hi => hb i hi 2 (by decide)).congr fun i _ =>
      (Function.iterate_succ_apply' T 2 (xFn i)).symm
  have s4 : Pack k (fun i => T^[4] (xFn i)) _ :=
    (swarStep1_sound hmo s3 fun i hi => hb i hi 3 (by decide)).congr fun i _ =>
      (Function.iterate_succ_apply' T 3 (xFn i)).symm
  have s5 : Pack k (fun i => T^[5] (xFn i)) _ :=
    (swarStep1_sound hmo s4 fun i hi => hb i hi 4 (by decide)).congr fun i _ =>
      (Function.iterate_succ_apply' T 4 (xFn i)).symm
  exact (swarStep1_sound hmo s5 fun i hi => hb i hi 5 (by decide)).congr fun i _ =>
    (Function.iterate_succ_apply' T 5 (xFn i)).symm

private theorem swarStep12_sound {k mo X : ℕ} {xFn : ℕ → ℕ}
    (hmo : Pack k (fun _ => 1) mo) (hX : Pack k xFn X)
    (hb : ∀ i < 2 ^ k, ∀ m < 12, T^[m] (xFn i) < 2 ^ 63) :
    Pack k (fun i => T^[12] (xFn i)) (swarStep12 mo X) := by
  unfold swarStep12
  have s6 : Pack k (fun i => T^[6] (xFn i)) (swarStep6 mo X) :=
    swarStep6_sound hmo hX fun i hi m hm => hb i hi m (by omega)
  have s12 := swarStep6_sound hmo s6 fun i hi m hm => by
    rw [← Function.iterate_add_apply]
    exact hb i hi (m + 6) (by omega)
  exact s12.congr fun i _ => by rw [← Function.iterate_add_apply]

/-- Loop invariant for a `2^k`-lane SWAR state at step `step`. -/
private structure Inv (k : ℕ) (nFn actFn xFn : ℕ → ℕ) (step N_m1 X act Nact : ℕ) : Prop where
  hn_lo : ∀ i < 2 ^ k, 2 ≤ nFn i
  hn_hi : ∀ i < 2 ^ k, nFn i < 2 ^ 63
  hN : Pack k (fun i => nFn i - 1) N_m1
  hact : Pack k actFn act
  hact_vals : ∀ i < 2 ^ k, actFn i = 0 ∨ actFn i = 2 ^ 63
  hNact : Nact = N_m1 + act
  hX : Pack k xFn X
  hdead : ∀ i < 2 ^ k, actFn i = 0 → xFn i = 0 ∧ ∃ j ≤ step, T^[j] (nFn i) < nFn i
  hlive : ∀ i < 2 ^ k, actFn i = 2 ^ 63 → xFn i = T^[step] (nFn i) ∧ xFn i < 2 ^ 63

private theorem Inv.done_of_act_zero {k step N_m1 X Nact : ℕ} {nFn actFn xFn : ℕ → ℕ}
    (h : Inv k nFn actFn xFn step N_m1 X 0 Nact) :
    ∀ i < 2 ^ k, ∃ j ≤ step, T^[j] (nFn i) < nFn i := by
  have hall : ∀ i < 2 ^ k, actFn i = 0 := (h.hact.eq_zero_iff).mp rfl
  intro i hi
  exact (h.hdead i hi (hall i hi)).2

/-- Soundness of drop detection and single-word lane zeroing. -/
private theorem Inv.dropStep {k step N_m1 X' act Nact : ℕ} {nFn actFn xFn' : ℕ → ℕ}
    (hn_lo : ∀ i < 2 ^ k, 2 ≤ nFn i)
    (hn_hi : ∀ i < 2 ^ k, nFn i < 2 ^ 63)
    (hN : Pack k (fun i => nFn i - 1) N_m1)
    (hact : Pack k actFn act)
    (hact_vals : ∀ i < 2 ^ k, actFn i = 0 ∨ actFn i = 2 ^ 63)
    (hNact : Nact = N_m1 + act)
    (hX' : Pack k xFn' X')
    (hdead : ∀ i < 2 ^ k, actFn i = 0 → xFn' i = 0 ∧ ∃ j ≤ step, T^[j] (nFn i) < nFn i)
    (hlive : ∀ i < 2 ^ k, actFn i = 2 ^ 63 → xFn' i = T^[step] (nFn i) ∧ xFn' i < 2 ^ 63) :
    let dropped := Nat.land (Nact - X') act
    let act' := act - dropped
    (dropped = 0 → Inv k nFn actFn xFn' step N_m1 X' act Nact) ∧
    (dropped ≠ 0 → act' = 0 → ∀ i < 2 ^ k, ∃ j ≤ step, T^[j] (nFn i) < nFn i) ∧
    (dropped ≠ 0 → act' ≠ 0 →
      ∃ actFn' xFn'', Inv k nFn actFn' xFn'' step N_m1
        (Nat.land X' ((act' >>> 63) * 9223372036854775807)) act' (N_m1 + act')) := by
  subst hNact
  dsimp only
  have hNact_pack : Pack k (fun i => (nFn i - 1) + actFn i) (N_m1 + act) :=
    hN.add hact fun i hi => by
      have := hn_hi i hi
      rcases hact_vals i hi with h0 | h1 <;> omega
  have hXle : ∀ i < 2 ^ k, xFn' i ≤ (nFn i - 1) + actFn i := fun i hi => by
    rcases hact_vals i hi with h0 | h1
    · rw [(hdead i hi h0).1]; omega
    · have := (hlive i hi h1).2; omega
  have hdiff : Pack k (fun i => ((nFn i - 1) + actFn i) - xFn' i) ((N_m1 + act) - X') :=
    hNact_pack.sub hX' hXle
  let dropFn : ℕ → ℕ := fun i => Nat.land (((nFn i - 1) + actFn i) - xFn' i) (actFn i)
  have hdrop : Pack k dropFn (Nat.land ((N_m1 + act) - X') act) := hdiff.land hact
  have hdrop_eq : ∀ i < 2 ^ k, dropFn i =
      if actFn i = 2 ^ 63 ∧ xFn' i < nFn i then 2 ^ 63 else 0 := fun i hi => by
    dsimp only [dropFn]
    rcases hact_vals i hi with h0 | h1
    · rw [h0]; simp [Nat.land_eq]
    · rw [h1, drop_lane_active (hn_lo i hi) (hn_hi i hi) (hlive i hi h1).2]
      simp
  have hdrop_le : ∀ i < 2 ^ k, dropFn i ≤ actFn i := fun i hi => by
    rw [hdrop_eq i hi]
    rcases hact_vals i hi with h0 | h1 <;> split_ifs <;> omega
  let actFn' : ℕ → ℕ := fun i => actFn i - dropFn i
  set dropped := Nat.land ((N_m1 + act) - X') act
  set act' := act - dropped
  have hact' : Pack k actFn' act' := hact.sub hdrop hdrop_le
  have hact'_vals : ∀ i < 2 ^ k, actFn' i = 0 ∨ actFn' i = 2 ^ 63 := fun i hi => by
    dsimp only [actFn']
    rw [hdrop_eq i hi]
    rcases hact_vals i hi with h0 | h1 <;> split_ifs <;> omega
  refine ⟨fun _ => ⟨hn_lo, hn_hi, hN, hact, hact_vals, rfl, hX', hdead, hlive⟩, ?_, ?_⟩
  · intro _ haz i hi
    have ha'0 : actFn' i = 0 := hact'.eq_zero_iff.mp haz i hi
    rcases hact_vals i hi with h0 | h1
    · exact (hdead i hi h0).2
    · dsimp only [actFn'] at ha'0
      rw [hdrop_eq i hi] at ha'0
      split_ifs at ha'0 with hcond
      · exact ⟨step, le_rfl, (hlive i hi h1).1 ▸ hcond.2⟩
      · omega
  · intro _ _
    have hsr : Pack k (fun i => actFn' i >>> 63) (act' >>> 63) :=
      hact'.shiftRight_exact (by decide) fun i hi => by
        rcases hact'_vals i hi with h0 | h1
        · rw [h0]; exact dvd_zero _
        · rw [h1]
    have hsr1 : (2 ^ 63 : ℕ) >>> 63 = 1 := by decide
    have hsr_le1 : ∀ i < 2 ^ k, actFn' i >>> 63 ≤ 1 := fun i hi => by
      rcases hact'_vals i hi with h0 | h1
      · rw [h0]; decide
      · rw [h1, hsr1]
    have hmask : Pack k (fun i => (actFn' i >>> 63) * 9223372036854775807)
        ((act' >>> 63) * 9223372036854775807) :=
      hsr.mul_const_right fun i hi => by
        have h1 := hsr_le1 i hi
        have hlt64 : 9223372036854775807 < 2 ^ 64 := by decide
        calc (actFn' i >>> 63) * 9223372036854775807
            ≤ 1 * 9223372036854775807 := Nat.mul_le_mul_right _ h1
          _ < 2 ^ 64 := by omega
    have hX'' : Pack k (fun i => Nat.land (xFn' i) ((actFn' i >>> 63) * 9223372036854775807))
        (Nat.land X' ((act' >>> 63) * 9223372036854775807)) := hX'.land hmask
    refine ⟨actFn', fun i => Nat.land (xFn' i) ((actFn' i >>> 63) * 9223372036854775807),
      hn_lo, hn_hi, hN, hact', hact'_vals, rfl, hX'', ?_, ?_⟩
    · intro i hi h0
      have hval0 : Nat.land (xFn' i) ((actFn' i >>> 63) * 9223372036854775807) = 0 := by
        rw [h0]; simp [Nat.land_eq]
      refine ⟨hval0, ?_⟩
      rcases hact_vals i hi with ha0 | ha1
      · exact (hdead i hi ha0).2
      · dsimp only [actFn'] at h0
        rw [hdrop_eq i hi] at h0
        split_ifs at h0 with hcond
        · exact ⟨step, le_rfl, (hlive i hi ha1).1 ▸ hcond.2⟩
        · omega
    · intro i hi h1
      have ha1 : actFn i = 2 ^ 63 := by
        dsimp only [actFn'] at h1
        rcases hact_vals i hi with ha0 | ha1
        · rw [ha0] at h1; omega
        · exact ha1
      have hlt := (hlive i hi ha1).2
      have h92 : (9223372036854775807 : ℕ) = 2 ^ 63 - 1 := by decide
      rw [h1, hsr1, Nat.one_mul, h92, Nat.land_eq, Nat.and_two_pow_sub_one_of_lt_two_pow hlt]
      exact hlive i hi ha1

private theorem swar_postStep_sound {k step δ rem N_m1 X' act Nact : ℕ} {nFn actFn xFn' : ℕ → ℕ}
    (hstep_le : step + rem ≤ 400)
    (hδ_le : δ ≤ rem)
    (hn_lo : ∀ i < 2 ^ k, 2 ≤ nFn i)
    (hn_hi : ∀ i < 2 ^ k, nFn i < 2 ^ 63)
    (hN : Pack k (fun i => nFn i - 1) N_m1)
    (hact : Pack k actFn act)
    (hact_vals : ∀ i < 2 ^ k, actFn i = 0 ∨ actFn i = 2 ^ 63)
    (hNact : Nact = N_m1 + act)
    (hX' : Pack k xFn' X')
    (hdead : ∀ i < 2 ^ k, actFn i = 0 → xFn' i = 0 ∧ ∃ j ≤ step + δ, T^[j] (nFn i) < nFn i)
    (hlive : ∀ i < 2 ^ k, actFn i = 2 ^ 63 → xFn' i = T^[step + δ] (nFn i) ∧ xFn' i < 2 ^ 63)
    {cont : ℕ → ℕ → ℕ → ℕ → Bool}
    (hcont : ∀ Xc actc Nactc actFnc xFnc,
      Inv k nFn actFnc xFnc (step + δ) N_m1 Xc actc Nactc →
      cont Xc actc Nactc (rem - δ) = true →
      ∀ i < 2 ^ k, ∃ j ≤ 400, T^[j] (nFn i) < nFn i)
    (hres : (let dropped := Nat.land (Nact - X') act
      if dropped == 0 then cont X' act Nact (rem - δ)
      else
        let act' := act - dropped
        if act' == 0 then true
        else cont (Nat.land X' ((act' >>> 63) * 9223372036854775807)) act' (N_m1 + act') (rem - δ)) = true) :
    ∀ i < 2 ^ k, ∃ j ≤ 400, T^[j] (nFn i) < nFn i := by
  have hds := Inv.dropStep hn_lo hn_hi hN hact hact_vals hNact hX' hdead hlive
  dsimp only at hds hres
  set dropped := Nat.land (Nact - X') act
  set act' := act - dropped
  by_cases hdz : dropped = 0
  · rw [if_pos (beq_iff_eq.mpr hdz)] at hres
    exact hcont X' act Nact actFn xFn' (hds.1 hdz) hres
  · rw [if_neg (fun h => hdz (beq_iff_eq.mp h))] at hres
    by_cases haz : act' = 0
    · intro i hi
      obtain ⟨j, hj, hlt⟩ := hds.2.1 hdz haz i hi
      exact ⟨j, by omega, hlt⟩
    · rw [if_neg (fun h => haz (beq_iff_eq.mp h))] at hres
      obtain ⟨actFn', xFn'', hinv''⟩ := hds.2.2 hdz haz
      exact hcont _ act' (N_m1 + act') actFn' xFn'' hinv'' hres

/-- Zero-split SWAR loop (pure structural recursion on `fuel`, zero `WellFounded.fix`). -/
private def swarLoop (mo gd55 gd58 gd62 N_m1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, act, _, _ => act == 0
  | fuel + 1, X, act, Nact, rem =>
      if act == 0 then true
      else if rem == 0 then false
      else if decide (18 < rem) && (Nat.land X gd55 == 0) then
        let X' := swarStep12 mo X
        let dropped := Nat.land (Nact - X') act
        if dropped == 0 then
          swarLoop mo gd55 gd58 gd62 N_m1 fuel X' act Nact (rem - 12)
        else
          let act' := act - dropped
          if act' == 0 then true
          else
            let X'' := Nat.land X' ((act' >>> 63) * 9223372036854775807)
            swarLoop mo gd55 gd58 gd62 N_m1 fuel X'' act' (N_m1 + act') (rem - 12)
      else if decide (12 < rem) && (Nat.land X gd58 == 0) then
        let X' := swarStep6 mo X
        let dropped := Nat.land (Nact - X') act
        if dropped == 0 then
          swarLoop mo gd55 gd58 gd62 N_m1 fuel X' act Nact (rem - 6)
        else
          let act' := act - dropped
          if act' == 0 then true
          else
            let X'' := Nat.land X' ((act' >>> 63) * 9223372036854775807)
            swarLoop mo gd55 gd58 gd62 N_m1 fuel X'' act' (N_m1 + act') (rem - 6)
      else if Nat.land X gd62 == 0 then
        let X' := swarStep1 mo X
        let dropped := Nat.land (Nact - X') act
        if dropped == 0 then
          swarLoop mo gd55 gd58 gd62 N_m1 fuel X' act Nact (rem - 1)
        else
          let act' := act - dropped
          if act' == 0 then true
          else
            let X'' := Nat.land X' ((act' >>> 63) * 9223372036854775807)
            swarLoop mo gd55 gd58 gd62 N_m1 fuel X'' act' (N_m1 + act') (rem - 1)
      else false

private theorem swarLoop_sound {k mo gd55 gd58 gd62 N_m1 : ℕ} {nFn : ℕ → ℕ}
    (hmo : Pack k (fun _ => 1) mo)
    (hgd55 : Pack k (fun _ => 511 * 2 ^ 55) gd55)
    (hgd58 : Pack k (fun _ => 63 * 2 ^ 58) gd58)
    (hgd62 : Pack k (fun _ => 3 * 2 ^ 62) gd62) :
    ∀ fuel step X act Nact rem actFn xFn,
      step + rem ≤ 400 →
      Inv k nFn actFn xFn step N_m1 X act Nact →
      swarLoop mo gd55 gd58 gd62 N_m1 fuel X act Nact rem = true →
      ∀ i < 2 ^ k, ∃ j ≤ 400, T^[j] (nFn i) < nFn i
  | 0, step, _, act, _, rem, _, _, h400, hinv, hres => by
      unfold swarLoop at hres
      have hact0 : act = 0 := beq_iff_eq.mp hres
      subst hact0
      intro i hi
      obtain ⟨j, hj, hlt⟩ := hinv.done_of_act_zero i hi
      exact ⟨j, by omega, hlt⟩
  | fuel + 1, step, X, act, Nact, rem, actFn, xFn, h400, hinv, hres => by
      unfold swarLoop at hres
      by_cases hact0 : act = 0
      · subst hact0
        intro i hi
        obtain ⟨j, hj, hlt⟩ := hinv.done_of_act_zero i hi
        exact ⟨j, by omega, hlt⟩
      · rw [if_neg (fun h => hact0 (beq_iff_eq.mp h))] at hres
        by_cases hrem0 : rem = 0
        · rw [if_pos (beq_iff_eq.mpr hrem0)] at hres
          cases hres
        · rw [if_neg (fun h => hrem0 (beq_iff_eq.mp h))] at hres
          by_cases h12 : (decide (18 < rem) && (Nat.land X gd55 == 0)) = true
          · rw [if_pos h12] at hres
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h12
            obtain ⟨hrem18, hX55_zero⟩ := h12
            have hX55_pack := hinv.hX.land hgd55
            have hX55 : ∀ i < 2 ^ k, xFn i < 2 ^ 55 := fun i hi =>
              lt_two_pow_55_of_land_mask55 (hinv.hX.lane_lt i hi)
                (hX55_pack.eq_zero_iff.mp hX55_zero i hi)
            have hX12 := swarStep12_sound hmo hinv.hX fun i hi m hm =>
              T_iter_lt_63_of_lt_55 (hX55 i hi) (by omega)
            exact swar_postStep_sound (δ := 12) (cont := swarLoop mo gd55 gd58 gd62 N_m1 fuel)
              h400 (by omega) hinv.hn_lo hinv.hn_hi hinv.hN hinv.hact hinv.hact_vals hinv.hNact hX12
              (fun i hi h0 => by
                obtain ⟨hx0, j, hj, hlt⟩ := hinv.hdead i hi h0
                exact ⟨by rw [hx0, T_iter_zero], j, by omega, hlt⟩)
              (fun i hi h1 => by
                obtain ⟨hxeq, _⟩ := hinv.hlive i hi h1
                refine ⟨?_, T_iter_lt_63_of_lt_55 (hX55 i hi) le_rfl⟩
                rw [hxeq, ← Function.iterate_add_apply, Nat.add_comm])
              (fun Xc actc Nactc actFnc xFnc hinv_c hres_c =>
                swarLoop_sound hmo hgd55 hgd58 hgd62 fuel (step + 12) Xc actc Nactc (rem - 12)
                  actFnc xFnc (by omega) hinv_c hres_c)
              hres
          · rw [if_neg h12] at hres
            by_cases h6 : (decide (12 < rem) && (Nat.land X gd58 == 0)) = true
            · rw [if_pos h6] at hres
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h6
              obtain ⟨hrem12, hX58_zero⟩ := h6
              have hX58_pack := hinv.hX.land hgd58
              have hX58 : ∀ i < 2 ^ k, xFn i < 2 ^ 58 := fun i hi =>
                lt_two_pow_58_of_land_mask58 (hinv.hX.lane_lt i hi)
                  (hX58_pack.eq_zero_iff.mp hX58_zero i hi)
              have hX6 := swarStep6_sound hmo hinv.hX fun i hi m hm =>
                T_iter_lt_63_of_lt_58 (hX58 i hi) (by omega)
              exact swar_postStep_sound (δ := 6) (cont := swarLoop mo gd55 gd58 gd62 N_m1 fuel)
                h400 (by omega) hinv.hn_lo hinv.hn_hi hinv.hN hinv.hact hinv.hact_vals hinv.hNact hX6
                (fun i hi h0 => by
                  obtain ⟨hx0, j, hj, hlt⟩ := hinv.hdead i hi h0
                  exact ⟨by rw [hx0, T_iter_zero], j, by omega, hlt⟩)
                (fun i hi h1 => by
                  obtain ⟨hxeq, _⟩ := hinv.hlive i hi h1
                  refine ⟨?_, T_iter_lt_63_of_lt_58 (hX58 i hi) le_rfl⟩
                  rw [hxeq, ← Function.iterate_add_apply, Nat.add_comm])
                (fun Xc actc Nactc actFnc xFnc hinv_c hres_c =>
                  swarLoop_sound hmo hgd55 hgd58 hgd62 fuel (step + 6) Xc actc Nactc (rem - 6)
                    actFnc xFnc (by omega) hinv_c hres_c)
                hres
            · rw [if_neg h6] at hres
              by_cases h1 : (Nat.land X gd62 == 0) = true
              · rw [if_pos h1] at hres
                have hX62_zero : Nat.land X gd62 = 0 := beq_iff_eq.mp h1
                have hX62_pack := hinv.hX.land hgd62
                have hX62 : ∀ i < 2 ^ k, xFn i < 2 ^ 62 := fun i hi =>
                  lt_two_pow_62_of_land_mask62 (hinv.hX.lane_lt i hi)
                    (hX62_pack.eq_zero_iff.mp hX62_zero i hi)
                have hX1 := swarStep1_sound hmo hinv.hX fun i hi =>
                  lt_trans (hX62 i hi) (by decide)
                exact swar_postStep_sound (δ := 1) (cont := swarLoop mo gd55 gd58 gd62 N_m1 fuel)
                  h400 (by omega) hinv.hn_lo hinv.hn_hi hinv.hN hinv.hact hinv.hact_vals hinv.hNact hX1
                  (fun i hi h0 => by
                    obtain ⟨hx0, j, hj, hlt⟩ := hinv.hdead i hi h0
                    exact ⟨by rw [hx0, T_zero], j, by omega, hlt⟩)
                  (fun i hi h1' => by
                    obtain ⟨hxeq, _⟩ := hinv.hlive i hi h1'
                    refine ⟨?_, T_lt_63_of_lt_62 (hX62 i hi)⟩
                    rw [hxeq]; exact (Function.iterate_succ_apply' T step (nFn i)).symm)
                  (fun Xc actc Nactc actFnc xFnc hinv_c hres_c =>
                    swarLoop_sound hmo hgd55 hgd58 hgd62 fuel (step + 1) Xc actc Nactc (rem - 1)
                      actFnc xFnc (by omega) hinv_c hres_c)
                  hres
              · rw [if_neg h1] at hres
                cases hres

/-! ### Section 5: Packed leaves and the affine sieve -/

private structure BlkTbl where
  mo   : ℕ
  mr   : ℕ
  mtop : ℕ
  gd55 : ℕ
  gd58 : ℕ
  gd62 : ℕ

private abbrev Ctx := BlkTbl

private def mkBlk (t : ℕ × ℕ × ℕ) : BlkTbl :=
  { mo   := t.1
    mr   := t.2.1
    mtop := t.1 <<< 63
    gd55 := t.1 * 18410715276690587648
    gd58 := t.1 * 18158513697557839872
    gd62 := t.1 * 13835058055282163712 }

private def mkCtx : Ctx := mkBlk (mkTables 12)

private def BlkValid (k : ℕ) (b : BlkTbl) : Prop :=
  Pack k (fun _ => 1) b.mo ∧
  Pack k (fun i => i) b.mr ∧
  Pack k (fun _ => 2 ^ 63) b.mtop ∧
  Pack k (fun _ => 511 * 2 ^ 55) b.gd55 ∧
  Pack k (fun _ => 63 * 2 ^ 58) b.gd58 ∧
  Pack k (fun _ => 3 * 2 ^ 62) b.gd62

private theorem mkBlk_sound {k : ℕ} {t : ℕ × ℕ × ℕ}
    (ho : Pack k (fun _ => 1) t.1) (hr : Pack k (fun i => i) t.2.1) :
    BlkValid k (mkBlk t) := by
  have h55 : (18410715276690587648 : ℕ) = 511 * 2 ^ 55 := by decide
  have h58 : (18158513697557839872 : ℕ) = 63 * 2 ^ 58 := by decide
  have h62 : (13835058055282163712 : ℕ) = 3 * 2 ^ 62 := by decide
  refine ⟨ho, hr, ?_, ?_, ?_, ?_⟩
  · exact (ho.shiftLeft_small fun _ _ => by decide).congr fun _ _ => by decide
  · dsimp only [mkBlk]; rw [h55]
    exact (ho.mul_const_right fun _ _ => by decide).congr fun _ _ => Nat.one_mul _
  · dsimp only [mkBlk]; rw [h58]
    exact (ho.mul_const_right fun _ _ => by decide).congr fun _ _ => Nat.one_mul _
  · dsimp only [mkBlk]; rw [h62]
    exact (ho.mul_const_right fun _ _ => by decide).congr fun _ _ => Nat.one_mul _

private theorem mkCtx_sound : BlkValid 12 mkCtx := by
  obtain ⟨_, ho, hr⟩ := mkTables_sound 12 (by decide)
  exact mkBlk_sound ho hr

private def directSeed (n : ℕ) : Bool := n % 3 != 2 && n % 9 != 4

private def offsets (r : ℕ) : List ℕ :=
  (List.range 9).filter (fun b => directSeed (b+r))

private theorem offsets_length : ∀ r : Fin 9, (offsets r.val).length = 5 := by
  decide +kernel

private theorem offsets_value_bound : ∀ (r : Fin 9) (c : Fin 5),
    ((offsets r.val)[c.val]?.getD 0) < 9 := by decide +kernel

private def qLane (res : List ℕ) (t i : ℕ) : ℕ :=
  if t < 25 then 9*i + (1152*(t%5) + res[t/5]?.getD 0) else 0

private def rampTiles (ones ramp : ℕ) (res : List ℕ) : ℕ → ℕ → ℕ
  | 0, t => if t < 25 then 9*ramp + (1152*(t%5) + res[t/5]?.getD 0)*ones else 0
  | d+1, t => rampTiles ones ramp res d t +
      (rampTiles ones ramp res d (t+2^d) <<< (8192 <<< d))

private def compactRamp (r : ℕ) : ℕ :=
  let t := mkTables 7
  rampTiles t.1 t.2.1 (offsets r) 5 0

private theorem qLane_lt (r : Fin 9) (t i : ℕ) (hi : i < 128) :
    qLane (offsets r.val) t i < 5760 := by
  unfold qLane
  split_ifs with ht
  · have hc : t / 5 < 5 := by omega
    have hb := offsets_value_bound r ⟨t/5, hc⟩
    have hm := Nat.mod_lt t (by decide : 0 < 5)
    dsimp only at hb
    omega
  · decide

private theorem rampTiles_pack (r : Fin 9) (ones ramp : ℕ)
    (ho : Pack 7 (fun _ => 1) ones) (hr : Pack 7 (fun i => i) ramp) :
    ∀ d t, Pack (d+7)
      (fun i => qLane (offsets r.val) (t + i/128) (i%128))
      (rampTiles ones ramp (offsets r.val) d t)
  | 0, t => by
    have hp : Pack 7 (qLane (offsets r.val) t)
        (rampTiles ones ramp (offsets r.val) 0 t) := by
      unfold rampTiles
      by_cases ht : t < 25
      · rw [if_pos ht]
        let b := 1152*(t%5) + (offsets r.val)[t/5]?.getD 0
        have hbound : ∀ i < 128, 9*i+b < 2^64 := by
          intro i hi
          have h := qLane_lt r t i hi
          rw [qLane, if_pos ht] at h
          exact h.trans (by decide)
        have p1 : Pack 7 (fun i => 9*i) (9*ramp) :=
          hr.mul_const fun i hi => (Nat.le_add_right _ _).trans_lt (hbound i hi)
        have p2 : Pack 7 (fun _ => b) (b*ones) :=
          (ho.mul_const fun _ _ => by simpa using hbound 0 (by decide)).congr
            fun _ _ => Nat.mul_one _
        exact (p1.add p2 hbound).congr fun i _ => by simp [qLane, ht, b]
      · rw [if_neg ht]
        have hz : Pack 7 (fun _ => 0) 0 := by
          simpa using (hr.mul_const (c := 0) fun _ _ => by simp)
        exact hz.congr fun _ _ => by simp [qLane, ht]
    exact hp.congr fun i hi => by
      have hi' : i < 128 := hi
      simp [Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi']
  | d+1, t => by
    have hl := rampTiles_pack r ones ramp ho hr d t
    have hh := rampTiles_pack r ones ramp ho hr d (t + 2^d)
    have hpow : 2^(d+7) = 128*2^d := by rw [pow_add]; ring
    have hshift : (8192 : ℕ) <<< d = 64 * 2^(d+7) := by
      rw [Nat.shiftLeft_eq, hpow]
      ring
    have hh' : Pack (d+7)
        (fun i => qLane (offsets r.val) (t + (i + 2^(d+7))/128) ((i + 2^(d+7))%128))
        (rampTiles ones ramp (offsets r.val) d (t+2^d)) := by
      apply hh.congr
      intro i _
      rw [hpow]
      congr 1 <;> omega
    rw [show d + 1 + 7 = d + 7 + 1 by omega, rampTiles, Nat.shiftLeft_eq, hshift]
    exact ⟨_, _, hl, hh', rfl⟩

private theorem compactRamp_pack (r : Fin 9) :
    Pack 12 (fun i => qLane (offsets r.val) (i/128) (i%128)) (compactRamp r.val) := by
  obtain ⟨_, ho, hr⟩ := mkTables_sound 7 (by decide)
  simpa [compactRamp] using rampTiles_pack r _ _ ho hr 5 0

private theorem compactRamp_covers (r : Fin 9) {q : ℕ} (hq : q < 5760)
    (hg : directSeed (q+r.val) = true) :
    ∃ i < 4096, qLane (offsets r.val) (i/128) (i%128) = q := by
  let b := q % 9
  let u := q / 9
  have hb : b < 9 := Nat.mod_lt q (by decide)
  have hu : u < 640 := by dsimp only [u]; omega
  have hqeq : b + 9*u = q := Nat.mod_add_div _ _
  have heq : q+r.val = (b+r.val) + 9*u := by omega
  have hgb : directSeed (b+r.val) = true := by
    have hm3 : ((b+r.val)+9*u) % 3 = (b+r.val) % 3 := by omega
    rw [directSeed, heq, hm3, Nat.add_mul_mod_self_left] at hg
    exact hg
  have hmem : b ∈ offsets r.val := List.mem_filter.mpr ⟨List.mem_range.mpr hb, hgb⟩
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.mp hmem
  have hc5 : c < 5 := by
    have h := List.getElem?_eq_some_iff.mp hc
    rw [← offsets_length r]
    exact h.choose
  let i := 640*c + u
  have hi : i < 4096 := by dsimp only [i]; omega
  have hit : i/128 = 5*c + u/128 := by dsimp only [i]; omega
  have him : i%128 = u%128 := by dsimp only [i]; omega
  have htile : i/128 < 25 := by omega
  have hslot : (i/128)/5 = c := by omega
  have hloc : (i/128)%5 = u/128 := by omega
  refine ⟨i, hi, ?_⟩
  rw [qLane, if_pos htile, hslot, hloc, him, hc]
  simp only [Option.getD_some]
  omega

/-- A single packed block checks all retained quotients and repeats the zero
quotient in the unused lanes. -/
private def checkLeaf (ctx : Ctx) (r x p2 p3 : ℕ) : Bool :=
  if p2 % 9 = 1 ∧ 2 ≤ r ∧ p2*5760+r < 2^63 ∧ p3*5760+x < 2^63 then
    let Q := compactRamp (r%9)
    let b := ctx
    let N_m1 := (p2*Q + r*b.mo) - b.mo
    let X0 := p3*Q + x*b.mo
    swarLoop b.mo b.gd55 b.gd58 b.gd62 N_m1 382 X0 b.mtop (N_m1+b.mtop) 382
  else false

private theorem checkLeaf_sound {r x p2 p3 : ℕ}
    (hT : ∀ q, T^[18] (p2 * q + r) = p3 * q + x)
    (hok : checkLeaf mkCtx r x p2 p3 = true) :
    ∀ q < 5760, directSeed (p2*q+r) = true →
      ∃ j ≤ 400, T^[j] (p2*q+r) < p2*q+r := by
  unfold checkLeaf at hok
  split_ifs at hok with hc
  obtain ⟨hpmod, hr, hnmax, hxmax⟩ := hc
  let rr : Fin 9 := ⟨r%9, Nat.mod_lt r (by decide)⟩
  let Q := compactRamp rr.val
  let qFn := fun i => qLane (offsets rr.val) (i/128) (i%128)
  let nFn := fun i => p2*qFn i + r
  let xFn := fun i => p3*qFn i + x
  let b := mkCtx
  obtain ⟨hmo, _, hmtop, hgd55, hgd58, hgd62⟩ := mkCtx_sound
  have hQ : Pack 12 qFn Q := compactRamp_pack rr
  have hn_lo : ∀ i < 2^12, 2 ≤ nFn i := fun i _ => by dsimp [nFn]; omega
  have hn_hi : ∀ i < 2^12, nFn i < 2^63 := by
    intro i _
    have h := Nat.mul_le_mul_left p2 (qLane_lt rr (i/128) (i%128) (Nat.mod_lt _ (by decide))).le
    dsimp [nFn, qFn]
    omega
  have hx_hi : ∀ i < 2^12, xFn i < 2^63 := by
    intro i _
    have h := Nat.mul_le_mul_left p3 (qLane_lt rr (i/128) (i%128) (Nat.mod_lt _ (by decide))).le
    dsimp [xFn, qFn]
    omega
  have hN_pack : Pack 12 nFn (p2*Q+r*b.mo) := by
    have pA : Pack 12 (fun i => p2*qFn i) (p2*Q) :=
      hQ.mul_const fun i hi => (Nat.le_add_right _ _).trans_lt ((hn_hi i hi).trans (by decide))
    have pB : Pack 12 (fun _ => r) (r*b.mo) :=
      (hmo.mul_const fun i hi => by have := hn_hi i hi; dsimp [nFn] at this; omega).congr
        fun _ _ => Nat.mul_one _
    exact pA.add pB fun i hi => (hn_hi i hi).trans (by decide)
  have hX_pack : Pack 12 xFn (p3*Q+x*b.mo) := by
    have pA : Pack 12 (fun i => p3*qFn i) (p3*Q) :=
      hQ.mul_const fun i hi => (Nat.le_add_right _ _).trans_lt ((hx_hi i hi).trans (by decide))
    have pB : Pack 12 (fun _ => x) (x*b.mo) :=
      (hmo.mul_const fun i hi => by have := hx_hi i hi; dsimp [xFn] at this; omega).congr
        fun _ _ => Nat.mul_one _
    exact pA.add pB fun i hi => (hx_hi i hi).trans (by decide)
  have hNm1_pack : Pack 12 (fun i => nFn i - 1) ((p2*Q+r*b.mo)-b.mo) :=
    hN_pack.sub hmo fun i hi => by have := hn_lo i hi; omega
  have hinv : Inv 12 nFn (fun _ => 2^63) xFn 18
      ((p2*Q+r*b.mo)-b.mo) (p3*Q+x*b.mo) b.mtop ((p2*Q+r*b.mo)-b.mo+b.mtop) :=
    ⟨hn_lo, hn_hi, hNm1_pack, hmtop, fun _ _ => Or.inr rfl, rfl,
     hX_pack, fun _ _ h0 => by omega, fun i hi _ => ⟨(hT (qFn i)).symm, hx_hi i hi⟩⟩
  have hres := swarLoop_sound hmo hgd55 hgd58 hgd62 382 18 _ _ _ 382
    (fun _ => 2^63) xFn (by decide) hinv hok
  intro q hq hg
  have hm : ∀ m ∈ [3, 9], (p2*q+r)%m = (q+rr.val)%m := by
    intro m hm
    have hm' : m = 3 ∨ m = 9 := by simpa using hm
    rcases hm' with rfl | rfl
    · have hp : Nat.ModEq 3 p2 1 := by
        change p2 % 3 = 1 % 3
        omega
      have hr3 : Nat.ModEq 3 r rr.val := by
        change r % 3 = (r % 9) % 3
        omega
      simpa only [Nat.ModEq, Nat.one_mul] using (hp.mul_right q).add hr3
    · have hp : Nat.ModEq 9 p2 1 := hpmod
      have hr9 : Nat.ModEq 9 r rr.val := by
        change r % 9 = (r % 9) % 9
        rw [Nat.mod_mod]
      simpa only [Nat.ModEq, Nat.one_mul] using (hp.mul_right q).add hr9
  have hgood : directSeed (q+rr.val) = true := by
    unfold directSeed at hg ⊢
    simpa only [hm 3 (by simp), hm 9 (by simp)] using hg
  obtain ⟨i, hi, heq⟩ := compactRamp_covers rr hq hgood
  have hn : nFn i = p2*q+r := by simp only [nFn, qFn, heq]
  simpa only [hn] using hres i hi

private theorem step_affine_even {d p2 p3 r x : ℕ}
    (hT : ∀ q, T^[d] (p2 * q + r) = p3 * q + x) (hev : x % 2 = 0) :
    ∀ q, T^[d + 1] ((2 * p2) * q + r) = p3 * q + x / 2 := fun q => by
  rw [Function.iterate_succ_apply', show (2 * p2) * q + r = p2 * (2 * q) + r by ring, hT (2 * q)]
  have hrew : p3 * (2 * q) + x = 2 * (p3 * q) + x := by ring
  rw [hrew]
  have hmod : (2 * (p3 * q) + x) % 2 = 0 := by omega
  rw [T_even hmod]
  omega

private theorem step_affine_odd {d p2 p3 r x : ℕ}
    (hT : ∀ q, T^[d] (p2 * q + r) = p3 * q + x) (hodd : x % 2 ≠ 0) :
    ∀ q, T^[d + 1] ((2 * p2) * q + r) = (3 * p3) * q + (3 * x + 1) / 2 := fun q => by
  rw [Function.iterate_succ_apply', show (2 * p2) * q + r = p2 * (2 * q) + r by ring, hT (2 * q)]
  have hrew : p3 * (2 * q) + x = 2 * (p3 * q) + x := by ring
  rw [hrew]
  have hmod : (2 * (p3 * q) + x) % 2 ≠ 0 := by omega
  rw [T_odd hmod]
  have hrew2 : 3 * (2 * (p3 * q) + x) + 1 = 2 * ((3 * p3) * q) + (3 * x + 1) := by ring
  rw [hrew2]
  omega

private theorem step_affine_bit1_even {d p2 p3 r x : ℕ}
    (hT : ∀ q, T^[d] (p2 * q + r) = p3 * q + x) (hev : (x + p3) % 2 = 0) :
    ∀ q, T^[d + 1] ((2 * p2) * q + (r + p2)) = p3 * q + (x + p3) / 2 := fun q => by
  rw [Function.iterate_succ_apply',
    show (2 * p2) * q + (r + p2) = p2 * (2 * q + 1) + r by ring, hT (2 * q + 1)]
  have hrew : p3 * (2 * q + 1) + x = 2 * (p3 * q) + (x + p3) := by ring
  rw [hrew]
  have hmod : (2 * (p3 * q) + (x + p3)) % 2 = 0 := by omega
  rw [T_even hmod]
  omega

private theorem step_affine_bit1_odd {d p2 p3 r x : ℕ}
    (hT : ∀ q, T^[d] (p2 * q + r) = p3 * q + x) (hodd : (x + p3) % 2 ≠ 0) :
    ∀ q, T^[d + 1] ((2 * p2) * q + (r + p2)) = (3 * p3) * q + (3 * (x + p3) + 1) / 2 := fun q => by
  rw [Function.iterate_succ_apply',
    show (2 * p2) * q + (r + p2) = p2 * (2 * q + 1) + r by ring, hT (2 * q + 1)]
  have hrew : p3 * (2 * q + 1) + x = 2 * (p3 * q) + (x + p3) := by ring
  rw [hrew]
  have hmod : (2 * (p3 * q) + (x + p3)) % 2 ≠ 0 := by omega
  rw [T_odd hmod]
  have hrew2 : 3 * (2 * (p3 * q) + (x + p3)) + 1 = 2 * ((3 * p3) * q) + (3 * (x + p3) + 1) := by ring
  rw [hrew2]
  omega

private theorem prune_sound {d p2 p3 r x q : ℕ}
    (hd : d ≤ 400)
    (hT : T^[d] (p2 * q + r) = p3 * q + x)
    (hge2 : 2 ≤ p2 * q + r)
    (hpr : p3 < p2)
    (hconst : if r < 2 then p3 + x < p2 + r else x < r) :
    ∃ j ≤ 400, T^[j] (p2 * q + r) < p2 * q + r := by
  refine ⟨d, hd, ?_⟩
  rw [hT]
  split_ifs at hconst with hr2
  · have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0; omega
    have hmul : p3 * (q - 1) ≤ p2 * (q - 1) := Nat.mul_le_mul_right _ hpr.le
    have h1 : p3 * q = p3 * (q - 1) + p3 := by
      calc p3 * q = p3 * (q - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
        _ = p3 * (q - 1) + p3 := by ring
    have h2 : p2 * q = p2 * (q - 1) + p2 := by
      calc p2 * q = p2 * (q - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
        _ = p2 * (q - 1) + p2 := by ring
    omega
  · have hmul : p3 * q ≤ p2 * q := Nat.mul_le_mul_right q hpr.le
    omega


private def nextValue (x : ℕ) : ℕ := if x % 2 = 0 then x/2 else (3*x+1)/2
private def nextSlope (x m : ℕ) : ℕ := if x % 2 = 0 then m else 3*m

private def prunes (r x p m : ℕ) : Bool :=
  decide (m < p) && (if r < 2 then decide (m+x < p+r) else decide (x < r))

private theorem ofPrunes {d p m r x q : ℕ} (hd : d ≤ 400)
    (hT : ∀ z, T^[d] (p*z+r) = m*z+x) (hn : 2 ≤ p*q+r)
    (h : prunes r x p m = true) : ∃ j ≤ 400, T^[j] (p*q+r) < p*q+r := by
  unfold prunes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  apply prune_sound hd (hT q) hn h.1
  split_ifs with hr <;> simpa [hr] using h.2

private def sieve (ctx : Ctx) (fuel r x p m : ℕ) : Bool :=
  if prunes r x p m then true else
    match fuel with
    | 0 => checkLeaf ctx r x p m
    | f+1 =>
      sieve ctx f r (nextValue x) (2*p) (nextSlope x m) &&
      sieve ctx f (r+p) (nextValue (x+m)) (2*p) (nextSlope (x+m) m)
termination_by structural fuel

private theorem sieve_sound (f : ℕ) {d r x p m : ℕ}
    (hd : d+f=18) (hT : ∀ z, T^[d] (p*z+r) = m*z+x)
    (hok : sieve mkCtx f r x p m = true) :
    ∀ q < 5760*2^f, 2 ≤ p*q+r → directSeed (p*q+r) = true → ∃ j ≤ 400, T^[j] (p*q+r) < p*q+r := by
  induction f generalizing d r x p m with
  | zero =>
    intro q hq hn hg
    by_cases hp : prunes r x p m = true
    · exact ofPrunes (by omega) hT hn hp
    · have hc : checkLeaf mkCtx r x p m = true := by simpa [sieve, hp] using hok
      have : d = 18 := by omega
      subst d
      exact checkLeaf_sound hT hc q (by simpa using hq) hg
  | succ f ih =>
    intro q hq hn hg
    by_cases hp : prunes r x p m = true
    · exact ofPrunes (by omega) hT hn hp
    · simp only [sieve, hp, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok
      have hq' : q/2 < 5760*2^f := by
        rw [pow_succ, ← mul_assoc] at hq
        omega
      rcases Nat.mod_two_eq_zero_or_one q with he | ho
      · have hz : ∀ z, T^[d+1] ((2*p)*z+r) = nextSlope x m*z+nextValue x := by
          by_cases e : x%2=0
          · simpa [nextValue, nextSlope, e] using step_affine_even hT e
          · simpa [nextValue, nextSlope, e] using step_affine_odd hT e
        have eqn : (2*p)*(q/2)+r = p*q+r := by
          calc (2*p)*(q/2)+r = p*(2*(q/2))+r := by ring
               _ = _ := by rw [show 2*(q/2)=q by omega]
        have h := ih (by omega : (d+1)+f=18) hz hok.1 (q/2) hq' (eqn.symm ▸ hn) (eqn.symm ▸ hg)
        rwa [eqn] at h
      · have hz : ∀ z, T^[d+1] ((2*p)*z+(r+p)) = nextSlope (x+m) m*z+nextValue (x+m) := by
          by_cases e : (x+m)%2=0
          · simpa [nextValue, nextSlope, e] using step_affine_bit1_even hT e
          · simpa [nextValue, nextSlope, e] using step_affine_bit1_odd hT e
        have eqn : (2*p)*(q/2)+(r+p) = p*q+r := by
          calc (2*p)*(q/2)+(r+p) = p*(2*(q/2)+1)+r := by ring
               _ = _ := by rw [show 2*(q/2)+1=q by omega]
        have h := ih (by omega : (d+1)+f=18) hz hok.2 (q/2) hq' (eqn.symm ▸ hn) (eqn.symm ▸ hg)
        rwa [eqn] at h

private def checkLeafOrPrune (ctx : Ctx) (r x p m : ℕ) : Bool := sieve ctx 2 r x p m
private theorem checkLeafOrPrune_sound {r x p2 p3 : ℕ}
    (hT : ∀ q, T^[16] (p2 * q + r) = p3 * q + x)
    (hok : checkLeafOrPrune mkCtx r x p2 p3 = true) :
    ∀ q < 23040, 2 ≤ p2 * q + r → directSeed (p2 * q + r) = true → ∃ j ≤ 400, T^[j] (p2*q+r)<p2*q+r :=
  sieve_sound 2 (by decide : 16+2=18) hT hok
/-- Verifies a surviving depth-15 node `(r, x, 32768, p3)` by descending 1 bit to depth-16 leaves. -/
private def ok15 (r x p3 : ℕ) : Bool :=
  let ctx := mkCtx
  let ok0 :=
    if x % 2 = 0 then checkLeafOrPrune ctx r (x / 2) 65536 p3
    else checkLeafOrPrune ctx r ((3 * x + 1) / 2) 65536 (3 * p3)
  if !ok0 then false
  else if (x + p3) % 2 = 0 then checkLeafOrPrune ctx (r + 32768) ((x + p3) / 2) 65536 p3
  else checkLeafOrPrune ctx (r + 32768) ((3 * (x + p3) + 1) / 2) 65536 (3 * p3)

private theorem ok15_sound {r x p3 : ℕ}
    (hT : ∀ q, T^[15] (32768 * q + r) = p3 * q + x)
    (hok : ok15 r x p3 = true) :
    ∀ q < 46080, 2 ≤ 32768 * q + r → directSeed (32768 * q + r) = true → ∃ j ≤ 400, T^[j] (32768 * q + r) < 32768 * q + r := by
  intro q hq hge2 hg
  unfold ok15 at hok
  dsimp only at hok
  have hok0 : (if x % 2 = 0 then checkLeafOrPrune mkCtx r (x / 2) 65536 p3
      else checkLeafOrPrune mkCtx r ((3 * x + 1) / 2) 65536 (3 * p3)) = true := by
    cases h : (if x % 2 = 0 then checkLeafOrPrune mkCtx r (x / 2) 65536 p3
        else checkLeafOrPrune mkCtx r ((3 * x + 1) / 2) 65536 (3 * p3))
    · simp [h] at hok
    · rfl
  simp only [hok0, Bool.not_true, Bool.false_eq_true, ite_false] at hok
  have hq' : q / 2 < 23040 := by omega
  by_cases hqev : q % 2 = 0
  · have hq0 : 2 * (q / 2) = q := by omega
    have hqeq : 32768 * q + r = 65536 * (q / 2) + r := by
      calc 32768 * q + r = 32768 * (2 * (q / 2)) + r := by rw [hq0]
        _ = 65536 * (q / 2) + r := by ring
    rw [hqeq] at hge2 hg ⊢
    by_cases hxev : x % 2 = 0
    · rw [if_pos hxev] at hok0
      exact checkLeafOrPrune_sound (step_affine_even hT hxev) hok0 (q / 2) hq' hge2 hg
    · rw [if_neg hxev] at hok0
      exact checkLeafOrPrune_sound (step_affine_odd hT hxev) hok0 (q / 2) hq' hge2 hg
  · have hq1 : 2 * (q / 2) + 1 = q := by omega
    have hqeq : 32768 * q + r = 65536 * (q / 2) + (r + 32768) := by
      calc 32768 * q + r = 32768 * (2 * (q / 2) + 1) + r := by rw [hq1]
        _ = 65536 * (q / 2) + (r + 32768) := by ring
    rw [hqeq] at hge2 hg ⊢
    by_cases hyev : (x + p3) % 2 = 0
    · rw [if_pos hyev] at hok
      exact checkLeafOrPrune_sound (step_affine_bit1_even hT hyev) hok (q / 2) hq' hge2 hg
    · rw [if_neg hyev] at hok
      exact checkLeafOrPrune_sound (step_affine_bit1_odd hT hyev) hok (q / 2) hq' hge2 hg

private def AllOk : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (r, x, p3) :: tl => ok15 r x p3 = true ∧ AllOk tl

private theorem AllOk_append : ∀ {xs ys}, AllOk xs → AllOk ys → AllOk (xs ++ ys)
  | [], _, _, hys => hys
  | (_, _, _) :: _, _, ⟨h1, htl⟩, hys => ⟨h1, AllOk_append htl hys⟩

/-- Linear-time DFS-preorder verifier matching all surviving depth-15 Terras nodes against `acc`. -/
private def consumeTop15 : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (List (ℕ × ℕ × ℕ))
  | rem, r, x, p2, p3, acc =>
      if decide (p3 < p2) && (if r < 2 then decide (p3 + x < p2 + r) else decide (x < r)) then
        some acc
      else match rem with
        | 0 => match acc with
            | (r', x', p3') :: tl =>
                if r == r' && x == x' && p2 == 32768 && p3 == p3' then some tl else none
            | [] => none
        | rem' + 1 =>
            match (if x % 2 = 0 then consumeTop15 rem' r (x / 2) (2 * p2) p3 acc
                else consumeTop15 rem' r ((3 * x + 1) / 2) (2 * p2) (3 * p3) acc) with
            | none => none
            | some acc1 =>
                if (x + p3) % 2 = 0 then consumeTop15 rem' (r + p2) ((x + p3) / 2) (2 * p2) p3 acc1
                else consumeTop15 rem' (r + p2) ((3 * (x + p3) + 1) / 2) (2 * p2) (3 * p3) acc1

private theorem consumeTop15_sound : ∀ rem d r x p2 p3 acc rest,
    d + rem = 15 →
    (∀ q, T^[d] (p2 * q + r) = p3 * q + x) →
    AllOk acc →
    consumeTop15 rem r x p2 p3 acc = some rest →
    AllOk rest ∧
      ∀ q < 46080 * 2 ^ rem, 2 ≤ p2 * q + r → directSeed (p2 * q + r) = true → ∃ j ≤ 400, T^[j] (p2 * q + r) < p2 * q + r
  | rem, d, r, x, p2, p3, acc, rest, hd, hT, hall, hres => by
      unfold consumeTop15 at hres
      by_cases hpr : (decide (p3 < p2) && (if r < 2 then decide (p3 + x < p2 + r) else decide (x < r))) = true
      · rw [if_pos hpr] at hres
        injection hres with hacc
        subst hacc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
        have hconst : if r < 2 then p3 + x < p2 + r else x < r := by
          split_ifs with hr2
          · simpa [hr2] using hpr.2
          · simpa [hr2] using hpr.2
        exact ⟨hall, fun q _ hge2 _ => prune_sound (by omega) (hT q) hge2 hpr.1 hconst⟩
      · rw [if_neg hpr] at hres
        cases rem with
        | zero =>
            dsimp only at hres
            cases acc with
            | nil => cases hres
            | cons hd_acc tl =>
                rcases hd_acc with ⟨r', x', p3'⟩
                dsimp only at hres
                by_cases hmatch : (r == r' && x == x' && p2 == 32768 && p3 == p3') = true
                · rw [if_pos hmatch] at hres
                  injection hres with htl
                  subst htl
                  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hmatch
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmatch
                  have hd15 : d = 15 := by omega
                  subst hd15
                  dsimp only [AllOk] at hall
                  obtain ⟨hok15, hall_tl⟩ := hall
                  refine ⟨hall_tl, fun q hq hge2 hg => ?_⟩
                  simp only [Nat.pow_zero, Nat.mul_one] at hq
                  exact ok15_sound hT hok15 q hq hge2 hg
                · rw [if_neg hmatch] at hres
                  cases hres
        | succ rem' =>
            dsimp only at hres
            cases hr0 : (if x % 2 = 0 then consumeTop15 rem' r (x / 2) (2 * p2) p3 acc
                else consumeTop15 rem' r ((3 * x + 1) / 2) (2 * p2) (3 * p3) acc) with
            | none =>
                rw [hr0] at hres
                dsimp only at hres
                cases hres
            | some acc1 =>
                rw [hr0] at hres
                dsimp only at hres
                have h0 : AllOk acc1 ∧
                    ∀ q' < 46080 * 2 ^ rem', 2 ≤ (2 * p2) * q' + r →
                      directSeed ((2 * p2) * q' + r) = true →
                      ∃ j ≤ 400, T^[j] ((2 * p2) * q' + r) < (2 * p2) * q' + r := by
                  by_cases hxev : x % 2 = 0
                  · rw [if_pos hxev] at hr0
                    exact consumeTop15_sound rem' (d + 1) r (x / 2) (2 * p2) p3 acc acc1
                      (by omega) (step_affine_even hT hxev) hall hr0
                  · rw [if_neg hxev] at hr0
                    exact consumeTop15_sound rem' (d + 1) r ((3 * x + 1) / 2) (2 * p2) (3 * p3) acc acc1
                      (by omega) (step_affine_odd hT hxev) hall hr0
                have h1 : AllOk rest ∧
                    ∀ q' < 46080 * 2 ^ rem', 2 ≤ (2 * p2) * q' + (r + p2) →
                      directSeed ((2 * p2) * q' + (r + p2)) = true →
                      ∃ j ≤ 400, T^[j] ((2 * p2) * q' + (r + p2)) < (2 * p2) * q' + (r + p2) := by
                  by_cases hyev : (x + p3) % 2 = 0
                  · rw [if_pos hyev] at hres
                    exact consumeTop15_sound rem' (d + 1) (r + p2) ((x + p3) / 2) (2 * p2) p3 acc1 rest
                      (by omega) (step_affine_bit1_even hT hyev) h0.1 hres
                  · rw [if_neg hyev] at hres
                    exact consumeTop15_sound rem' (d + 1) (r + p2) ((3 * (x + p3) + 1) / 2) (2 * p2) (3 * p3) acc1 rest
                      (by omega) (step_affine_bit1_odd hT hyev) h0.1 hres
                refine ⟨h1.1, fun q hq hge2 hg => ?_⟩
                have hq' : q / 2 < 46080 * 2 ^ rem' := by rw [Nat.pow_succ] at hq; omega
                by_cases hqev : q % 2 = 0
                · have hq0 : 2 * (q / 2) = q := by omega
                  have hqeq : p2 * q + r = (2 * p2) * (q / 2) + r := by
                    calc p2 * q + r = p2 * (2 * (q / 2)) + r := by rw [hq0]
                      _ = (2 * p2) * (q / 2) + r := by ring
                  rw [hqeq] at hge2 hg ⊢
                  exact h0.2 (q / 2) hq' hge2 hg
                · have hq1 : 2 * (q / 2) + 1 = q := by omega
                  have hqeq : p2 * q + r = (2 * p2) * (q / 2) + (r + p2) := by
                    calc p2 * q + r = p2 * (2 * (q / 2) + 1) + r := by rw [hq1]
                      _ = (2 * p2) * (q / 2) + (r + p2) := by ring
                  rw [hqeq] at hge2 hg ⊢
                  exact h1.2 (q / 2) hq' hge2 hg



end Collatz.P.S0022Aux


namespace Collatz.P.S0022Aux.Merge

open Collatz

/-- A smaller seed's certified drop transfers across a common suffix if the merger is
reached no later from the larger seed and the smaller seed has not dropped before it. -/
theorem drop_of_merge {n m i j fuel : ℕ} (hmn : m < n) (hij : i ≤ j)
    (hmerge : T^[i] n = T^[j] m)
    (hnodrop : ∀ l, l < j → m ≤ T^[l] m)
    (hdrop : ∃ d, d ≤ fuel ∧ T^[d] m < m) :
    ∃ d, d ≤ fuel ∧ T^[d] n < n := by
  obtain ⟨d, hfuel, hdest⟩ := hdrop
  have hjd : j ≤ d := by
    by_contra! hbad
    exact hdest.not_ge (hnodrop d hbad)
  let tail := d - j
  have hd : tail + j = d := Nat.sub_add_cancel hjd
  refine ⟨tail + i, by omega, ?_⟩
  rw [Function.iterate_add_apply, hmerge, ← Function.iterate_add_apply, hd]
  exact hdest.trans hmn

theorem drop_of_coeff_merge {n m i j fuel : ℕ} (hmn : m < n) (hij : i ≤ j)
    (hmerge : T^[i] n = T^[j] m)
    (hcoeff : ∀ l, l < j → 2 ^ l ≤ 3 ^ oddCount T m l)
    (hdrop : ∃ d, d ≤ fuel ∧ T^[d] m < m) :
    ∃ d, d ≤ fuel ∧ T^[d] n < n := by
  refine drop_of_merge hmn hij hmerge (fun l hl => ?_) hdrop
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ l) _ (by positivity)
  exact (Nat.mul_le_mul_right m (hcoeff l hl)).trans (pow_oddCount_mul_le m l)

/-- Strong induction checks only seeds with no merger into a suitably synchronized
prefix of a smaller seed. -/
theorem dropsWithin_of_mergers (N fuel : ℕ)
    (cert : ∀ n, 2 ≤ n → n ≤ N →
      (∃ d, d ≤ fuel ∧ T^[d] n < n) ∨
      ∃ m i j, 2 ≤ m ∧ m < n ∧ i ≤ j ∧
        T^[i] n = T^[j] m ∧
        (∀ l, l < j → 2 ^ l ≤ 3 ^ oddCount T m l)) :
    Collatz.DropsWithin N fuel := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hN
    rcases cert n hn hN with hdrop | ⟨m, i, j, hm, hmn, hij, hmerge, hcoeff⟩
    · exact hdrop
    · exact drop_of_coeff_merge hmn hij hmerge hcoeff (ih m hmn hm (hmn.le.trans hN))

private theorem first_odd_predecessor (q : ℕ) : T (2 * q + 1) = 3 * q + 2 := by
  unfold T
  rw [if_neg (by omega)]
  omega

private theorem odd_odd_even_predecessor (q : ℕ) :
    T^[3] (8 * q + 3) = 9 * q + 4 := by
  have h1 : T (8 * q + 3) = 12 * q + 5 := by
    unfold T
    rw [if_neg (by omega)]
    omega
  have h2 : T (12 * q + 5) = 18 * q + 8 := by
    unfold T
    rw [if_neg (by omega)]
    omega
  have h3 : T (18 * q + 8) = 9 * q + 4 := by
    unfold T
    rw [if_pos (by omega)]
    omega
  change T (T (T (8 * q + 3))) = _
  rw [h1, h2, h3]

/-- An actual bounded-glide certificate can omit the four residue classes
2, 4, 5, 8 modulo 9, except for the trivial seed 2. -/
theorem dropsWithin_reduced_residues (N fuel : ℕ) (hfuel : 1 ≤ fuel)
    (cert : ∀ n, 2 ≤ n → n ≤ N → n % 3 ≠ 2 → n % 9 ≠ 4 →
      ∃ d, d ≤ fuel ∧ T^[d] n < n) :
    Collatz.DropsWithin N fuel := by
  apply dropsWithin_of_mergers
  intro n hn hN
  by_cases hn2 : n = 2
  · subst n
    exact Or.inl ⟨1, hfuel, by decide +kernel⟩
  by_cases h3 : n % 3 = 2
  · let q := n / 3
    have hnq : n = 3 * q + 2 := by dsimp [q]; omega
    refine Or.inr ⟨2 * q + 1, 0, 1, by omega, by omega, by decide, ?_, ?_⟩
    · rw [Function.iterate_zero_apply, Function.iterate_one, first_odd_predecessor, ← hnq]
    · intro l hl
      interval_cases l
      simp [oddCount]
  by_cases h9 : n % 9 = 4
  · let q := n / 9
    have hnq : n = 9 * q + 4 := by dsimp [q]; omega
    refine Or.inr ⟨8 * q + 3, 0, 3, by omega, by omega, by decide, ?_, ?_⟩
    · rw [Function.iterate_zero_apply, odd_odd_even_predecessor, ← hnq]
    · intro l hl
      have hodd : (8 * q + 3) % 2 = 1 := by omega
      have hnext : T (8 * q + 3) % 2 = 1 := by
        unfold T
        rw [if_neg (by omega)]
        omega
      interval_cases l <;> norm_num [oddCount, hodd, hnext]
  exact Or.inl (cert n hn hN h3 h9)

end Collatz.P.S0022Aux.Merge



namespace Collatz.P.S0022Aux

/-- Assemble the filtered preorder cover and the smaller-seed transfer. -/
private theorem drops_of_verified_nodes (nodes : List (ℕ × ℕ × ℕ))
    (hnodes : AllOk nodes) (hcover : consumeTop15 15 0 0 1 1 nodes = some []) :
    DropsWithin 1500000000 400 := by
  apply Collatz.P.S0022Aux.Merge.dropsWithin_reduced_residues _ _ (by decide)
  intro n hn2 hnle h3 h9
  have hbase : ∀ q, T^[0] (1 * q + 0) = 1 * q + 0 := fun q => by simp
  have hq : n < 46080 * 2 ^ 15 := by omega
  have hgood : directSeed n = true := by simp [directSeed, h3, h9]
  have hres := (consumeTop15_sound 15 0 0 0 1 1 nodes [] rfl hbase hnodes hcover).2
    n hq (by simpa using hn2) (by simpa using hgood)
  simpa using hres

end Collatz.P.S0022Aux



namespace Collatz.P.S0022Aux

set_option Elab.async false

private theorem c0 : ok15 27 155 177147 = true := by decide +kernel
private theorem c1 : ok15 16411 29576 59049 = true := by decide +kernel
private theorem c2 : ok15 8219 133325 531441 = true := by decide +kernel
private theorem c3 : ok15 24603 133015 177147 = true := by decide +kernel
private theorem c4 : ok15 4123 7433 59049 = true := by decide +kernel
private theorem c5 : ok15 12315 22195 59049 = true := by decide +kernel
private theorem c6 : ok15 28699 155159 177147 = true := by decide +kernel
private theorem c7 : ok15 6171 33371 177147 = true := by decide +kernel
private theorem c8 : ok15 22555 40648 59049 = true := by decide +kernel
private theorem c9 : ok15 14363 25886 59049 = true := by decide +kernel
private theorem c10 : ok15 1051 5690 177147 = true := by decide +kernel
private theorem c11 : ok15 17435 282791 531441 = true := by decide +kernel
private theorem c12 : ok15 9243 449792 1594323 = true := by decide +kernel
private theorem c13 : ok15 25627 415651 531441 = true := by decide +kernel
private theorem c14 : ok15 5147 83501 531441 = true := by decide +kernel
private theorem c15 : ok15 21531 116407 177147 = true := by decide +kernel
private theorem c16 : ok15 13339 24040 59049 = true := by decide +kernel
private theorem c17 : ok15 29723 160694 177147 = true := by decide +kernel
private theorem c18 : ok15 3099 16762 177147 = true := by decide +kernel
private theorem c19 : ok15 19483 316007 531441 = true := by decide +kernel
private theorem c20 : ok15 11291 61049 177147 = true := by decide +kernel
private theorem c21 : ok15 27675 49874 59049 = true := by decide +kernel
private theorem c22 : ok15 7195 38906 177147 = true := by decide +kernel
private theorem c23 : ok15 23579 42493 59049 = true := by decide +kernel
private theorem c24 : ok15 15387 27731 59049 = true := by decide +kernel
private theorem c25 : ok15 4635 8356 59049 = true := by decide +kernel
private theorem c26 : ok15 21019 113642 177147 = true := by decide +kernel
private theorem c27 : ok15 29211 52643 59049 = true := by decide +kernel
private theorem c28 : ok15 5659 10201 59049 = true := by decide +kernel
private theorem c29 : ok15 22043 119177 177147 = true := by decide +kernel
private theorem c30 : ok15 30235 54488 59049 = true := by decide +kernel
private theorem c31 : ok15 19995 36035 59049 = true := by decide +kernel
private theorem c32 : ok15 11803 63818 177147 = true := by decide +kernel
private theorem c33 : ok15 28187 50797 59049 = true := by decide +kernel
private theorem c34 : ok15 7707 41674 177147 = true := by decide +kernel
private theorem c35 : ok15 24091 390743 531441 = true := by decide +kernel
private theorem c36 : ok15 15899 85961 177147 = true := by decide +kernel
private theorem c37 : ok15 32283 58178 59049 = true := by decide +kernel
private theorem c38 : ok15 283 4616 531441 = true := by decide +kernel
private theorem c39 : ok15 16667 90112 177147 = true := by decide +kernel
private theorem c40 : ok15 8475 15275 59049 = true := by decide +kernel
private theorem c41 : ok15 24859 134399 177147 = true := by decide +kernel
private theorem c42 : ok15 4379 7894 59049 = true := by decide +kernel
private theorem c43 : ok15 20763 112256 177147 = true := by decide +kernel
private theorem c44 : ok15 28955 52181 59049 = true := by decide +kernel
private theorem c45 : ok15 6427 11585 59049 = true := by decide +kernel
private theorem c46 : ok15 14619 26347 59049 = true := by decide +kernel
private theorem c47 : ok15 31003 167615 177147 = true := by decide +kernel
private theorem c48 : ok15 1307 63665 1594323 = true := by decide +kernel
private theorem c49 : ok15 17691 286942 531441 = true := by decide +kernel
private theorem c50 : ok15 9499 154082 531441 = true := by decide +kernel
private theorem c51 : ok15 25883 139934 177147 = true := by decide +kernel
private theorem c52 : ok15 5403 9739 59049 = true := by decide +kernel
private theorem c53 : ok15 21787 117791 177147 = true := by decide +kernel
private theorem c54 : ok15 13595 73504 177147 = true := by decide +kernel
private theorem c55 : ok15 29979 486233 531441 = true := by decide +kernel
private theorem c56 : ok15 3355 18146 177147 = true := by decide +kernel
private theorem c57 : ok15 19739 35573 59049 = true := by decide +kernel
private theorem c58 : ok15 11547 187298 531441 = true := by decide +kernel
private theorem c59 : ok15 27931 151006 177147 = true := by decide +kernel
private theorem c60 : ok15 7451 13430 59049 = true := by decide +kernel
private theorem c61 : ok15 15643 28192 59049 = true := by decide +kernel
private theorem c62 : ok15 32027 173150 177147 = true := by decide +kernel
private theorem c63 : ok15 795 4306 177147 = true := by decide +kernel
private theorem c64 : ok15 17179 278639 531441 = true := by decide +kernel
private theorem c65 : ok15 8987 48593 177147 = true := by decide +kernel
private theorem c66 : ok15 25371 45722 59049 = true := by decide +kernel
private theorem c67 : ok15 4891 26450 177147 = true := by decide +kernel
private theorem c68 : ok15 21275 38341 59049 = true := by decide +kernel
private theorem c69 : ok15 13083 23579 59049 = true := by decide +kernel
private theorem c70 : ok15 2843 46133 531441 = true := by decide +kernel
private theorem c71 : ok15 19227 103951 177147 = true := by decide +kernel
private theorem c72 : ok15 11035 19888 59049 = true := by decide +kernel
private theorem c73 : ok15 27419 148238 177147 = true := by decide +kernel
private theorem c74 : ok15 6939 337688 1594323 = true := by decide +kernel
private theorem c75 : ok15 23323 378283 531441 = true := by decide +kernel
private theorem c76 : ok15 15131 245423 531441 = true := by decide +kernel
private theorem c77 : ok15 31515 170381 177147 = true := by decide +kernel
private theorem c78 : ok15 1819 88573 1594323 = true := by decide +kernel
private theorem c79 : ok15 18203 2657204 4782969 = true := by decide +kernel
private theorem c80 : ok15 10011 487154 1594323 = true := by decide +kernel
private theorem c81 : ok15 26395 428105 531441 = true := by decide +kernel
private theorem c82 : ok15 5915 287864 1594323 = true := by decide +kernel
private theorem c83 : ok15 22299 361675 531441 = true := by decide +kernel
private theorem c84 : ok15 14107 228815 531441 = true := by decide +kernel
private theorem c85 : ok15 30491 164845 177147 = true := by decide +kernel
private theorem c86 : ok15 3867 6971 59049 = true := by decide +kernel
private theorem c87 : ok15 20251 109487 177147 = true := by decide +kernel
private theorem c88 : ok15 12059 65200 177147 = true := by decide +kernel
private theorem c89 : ok15 28443 461321 531441 = true := by decide +kernel
private theorem c90 : ok15 7963 129170 531441 = true := by decide +kernel
private theorem c91 : ok15 24347 131630 177147 = true := by decide +kernel
private theorem c92 : ok15 16155 262030 531441 = true := by decide +kernel
private theorem c93 : ok15 32539 1583252 1594323 = true := by decide +kernel
private theorem c94 : ok15 155 283 59049 = true := by decide +kernel
private theorem c95 : ok15 16539 89423 177147 = true := by decide +kernel
private theorem c96 : ok15 24731 44570 59049 = true := by decide +kernel
private theorem c97 : ok15 1179 2128 59049 = true := by decide +kernel
private theorem c98 : ok15 17563 94958 177147 = true := by decide +kernel
private theorem c99 : ok15 25755 46415 59049 = true := by decide +kernel
private theorem c100 : ok15 3227 17455 177147 = true := by decide +kernel
private theorem c101 : ok15 19611 318086 531441 = true := by decide +kernel
private theorem c102 : ok15 11419 61742 177147 = true := by decide +kernel
private theorem c103 : ok15 27803 50105 59049 = true := by decide +kernel
private theorem c104 : ok15 7323 39599 177147 = true := by decide +kernel
private theorem c105 : ok15 23707 42724 59049 = true := by decide +kernel
private theorem c106 : ok15 15515 27962 59049 = true := by decide +kernel
private theorem c107 : ok15 667 10844 531441 = true := by decide +kernel
private theorem c108 : ok15 17051 92188 177147 = true := by decide +kernel
private theorem c109 : ok15 8859 15967 59049 = true := by decide +kernel
private theorem c110 : ok15 25243 136475 177147 = true := by decide +kernel
private theorem c111 : ok15 4763 231821 1594323 = true := by decide +kernel
private theorem c112 : ok15 21147 342994 531441 = true := by decide +kernel
private theorem c113 : ok15 12955 210134 531441 = true := by decide +kernel
private theorem c114 : ok15 29339 158618 177147 = true := by decide +kernel
private theorem c115 : ok15 2715 14687 177147 = true := by decide +kernel
private theorem c116 : ok15 19099 34420 59049 = true := by decide +kernel
private theorem c117 : ok15 10907 19658 59049 = true := by decide +kernel
private theorem c118 : ok15 6811 36830 177147 = true := by decide +kernel
private theorem c119 : ok15 23195 41801 59049 = true := by decide +kernel
private theorem c120 : ok15 15003 243350 531441 = true := by decide +kernel
private theorem c121 : ok15 31387 169690 177147 = true := by decide +kernel
private theorem c122 : ok15 1691 9152 177147 = true := by decide +kernel
private theorem c123 : ok15 18075 32575 59049 = true := by decide +kernel
private theorem c124 : ok15 9883 17813 59049 = true := by decide +kernel
private theorem c125 : ok15 3739 60668 531441 = true := by decide +kernel
private theorem c126 : ok15 20123 108796 177147 = true := by decide +kernel
private theorem c127 : ok15 11931 21503 59049 = true := by decide +kernel
private theorem c128 : ok15 28315 153083 177147 = true := by decide +kernel
private theorem c129 : ok15 7835 14122 59049 = true := by decide +kernel
private theorem c130 : ok15 24219 130940 177147 = true := by decide +kernel
private theorem c131 : ok15 32411 58409 59049 = true := by decide +kernel
private theorem c132 : ok15 16795 30269 59049 = true := by decide +kernel
private theorem c133 : ok15 8603 46520 177147 = true := by decide +kernel
private theorem c134 : ok15 24987 45031 59049 = true := by decide +kernel
private theorem c135 : ok15 2459 13304 177147 = true := by decide +kernel
private theorem c136 : ok15 18843 33959 59049 = true := by decide +kernel
private theorem c137 : ok15 10651 172772 531441 = true := by decide +kernel
private theorem c138 : ok15 27035 146164 177147 = true := by decide +kernel
private theorem c139 : ok15 6555 11816 59049 = true := by decide +kernel
private theorem c140 : ok15 14747 26578 59049 = true := by decide +kernel
private theorem c141 : ok15 31131 168308 177147 = true := by decide +kernel
private theorem c142 : ok15 7579 40985 177147 = true := by decide +kernel
private theorem c143 : ok15 23963 43186 59049 = true := by decide +kernel
private theorem c144 : ok15 15771 28424 59049 = true := by decide +kernel
private theorem c145 : ok15 91 167 59049 = true := by decide +kernel
private theorem c146 : ok15 16475 89075 177147 = true := by decide +kernel
private theorem c147 : ok15 8283 44788 177147 = true := by decide +kernel
private theorem c148 : ok15 24667 400085 531441 = true := by decide +kernel
private theorem c149 : ok15 20571 37073 59049 = true := by decide +kernel
private theorem c150 : ok15 12379 66932 177147 = true := by decide +kernel
private theorem c151 : ok15 28763 51835 59049 = true := by decide +kernel
private theorem c152 : ok15 2139 11573 177147 = true := by decide +kernel
private theorem c153 : ok15 18523 33382 59049 = true := by decide +kernel
private theorem c154 : ok15 10331 167579 531441 = true := by decide +kernel
private theorem c155 : ok15 26715 144433 177147 = true := by decide +kernel
private theorem c156 : ok15 6235 33716 177147 = true := by decide +kernel
private theorem c157 : ok15 22619 366869 531441 = true := by decide +kernel
private theorem c158 : ok15 14427 702026 1594323 = true := by decide +kernel
private theorem c159 : ok15 30811 499729 531441 = true := by decide +kernel
private theorem c160 : ok15 1115 6038 177147 = true := by decide +kernel
private theorem c161 : ok15 17499 31537 59049 = true := by decide +kernel
private theorem c162 : ok15 9307 16775 59049 = true := by decide +kernel
private theorem c163 : ok15 5211 28181 177147 = true := by decide +kernel
private theorem c164 : ok15 21595 38918 59049 = true := by decide +kernel
private theorem c165 : ok15 13403 217403 531441 = true := by decide +kernel
private theorem c166 : ok15 29787 161041 177147 = true := by decide +kernel
private theorem c167 : ok15 19547 35228 59049 = true := by decide +kernel
private theorem c168 : ok15 11355 61397 177147 = true := by decide +kernel
private theorem c169 : ok15 27739 49990 59049 = true := by decide +kernel
private theorem c170 : ok15 603 1090 59049 = true := by decide +kernel
private theorem c171 : ok15 16987 91844 177147 = true := by decide +kernel
private theorem c172 : ok15 25179 45377 59049 = true := by decide +kernel
private theorem c173 : ok15 4699 8471 59049 = true := by decide +kernel
private theorem c174 : ok15 21083 113987 177147 = true := by decide +kernel
private theorem c175 : ok15 12891 69700 177147 = true := by decide +kernel
private theorem c176 : ok15 29275 474821 531441 = true := by decide +kernel
private theorem c177 : ok15 2651 4781 59049 = true := by decide +kernel
private theorem c178 : ok15 10843 19543 59049 = true := by decide +kernel
private theorem c179 : ok15 27227 147203 177147 = true := by decide +kernel
private theorem c180 : ok15 1627 2936 59049 = true := by decide +kernel
private theorem c181 : ok15 9819 17698 59049 = true := by decide +kernel
private theorem c182 : ok15 26203 141668 177147 = true := by decide +kernel
private theorem c183 : ok15 859 1552 59049 = true := by decide +kernel
private theorem c184 : ok15 17243 93230 177147 = true := by decide +kernel
private theorem c185 : ok15 25435 45839 59049 = true := by decide +kernel
private theorem c186 : ok15 1883 3397 59049 = true := by decide +kernel
private theorem c187 : ok15 18267 98765 177147 = true := by decide +kernel
private theorem c188 : ok15 26459 47684 59049 = true := by decide +kernel
private theorem c189 : ok15 3931 21262 177147 = true := by decide +kernel
private theorem c190 : ok15 20315 329507 531441 = true := by decide +kernel
private theorem c191 : ok15 12123 65549 177147 = true := by decide +kernel
private theorem c192 : ok15 28507 51374 59049 = true := by decide +kernel
private theorem c193 : ok15 8027 43406 177147 = true := by decide +kernel
private theorem c194 : ok15 24411 43993 59049 = true := by decide +kernel
private theorem c195 : ok15 16219 29231 59049 = true := by decide +kernel
private theorem c196 : ok15 251 1367 177147 = true := by decide +kernel
private theorem c197 : ok15 16635 29980 59049 = true := by decide +kernel
private theorem c198 : ok15 8443 136961 531441 = true := by decide +kernel
private theorem c199 : ok15 24827 134227 177147 = true := by decide +kernel
private theorem c200 : ok15 4347 23510 177147 = true := by decide +kernel
private theorem c201 : ok15 20731 336251 531441 = true := by decide +kernel
private theorem c202 : ok15 12539 610172 1594323 = true := by decide +kernel
private theorem c203 : ok15 28923 469111 531441 = true := by decide +kernel
private theorem c204 : ok15 18683 33671 59049 = true := by decide +kernel
private theorem c205 : ok15 10491 56726 177147 = true := by decide +kernel
private theorem c206 : ok15 26875 48433 59049 = true := by decide +kernel
private theorem c207 : ok15 6395 34582 177147 = true := by decide +kernel
private theorem c208 : ok15 22779 369467 531441 = true := by decide +kernel
private theorem c209 : ok15 14587 78869 177147 = true := by decide +kernel
private theorem c210 : ok15 30971 55814 59049 = true := by decide +kernel
private theorem c211 : ok15 17659 31826 59049 = true := by decide +kernel
private theorem c212 : ok15 9467 51191 177147 = true := by decide +kernel
private theorem c213 : ok15 25851 46588 59049 = true := by decide +kernel
private theorem c214 : ok15 3323 17975 177147 = true := by decide +kernel
private theorem c215 : ok15 19707 35516 59049 = true := by decide +kernel
private theorem c216 : ok15 11515 186785 531441 = true := by decide +kernel
private theorem c217 : ok15 27899 150835 177147 = true := by decide +kernel
private theorem c218 : ok15 7419 13373 59049 = true := by decide +kernel
private theorem c219 : ok15 15611 28135 59049 = true := by decide +kernel
private theorem c220 : ok15 31995 172979 177147 = true := by decide +kernel
private theorem c221 : ok15 763 1379 59049 = true := by decide +kernel
private theorem c222 : ok15 8955 16141 59049 = true := by decide +kernel
private theorem c223 : ok15 25339 136997 177147 = true := by decide +kernel
private theorem c224 : ok15 2811 5069 59049 = true := by decide +kernel
private theorem c225 : ok15 19195 103781 177147 = true := by decide +kernel
private theorem c226 : ok15 11003 59494 177147 = true := by decide +kernel
private theorem c227 : ok15 27387 444203 531441 = true := by decide +kernel
private theorem c228 : ok15 23291 41975 59049 = true := by decide +kernel
private theorem c229 : ok15 15099 81638 177147 = true := by decide +kernel
private theorem c230 : ok15 31483 56737 59049 = true := by decide +kernel
private theorem c231 : ok15 7931 14296 59049 = true := by decide +kernel
private theorem c232 : ok15 24315 131462 177147 = true := by decide +kernel
private theorem c233 : ok15 32507 58583 59049 = true := by decide +kernel
private theorem c234 : ok15 23547 42437 59049 = true := by decide +kernel
private theorem c235 : ok15 15355 83024 177147 = true := by decide +kernel
private theorem c236 : ok15 31739 57199 59049 = true := by decide +kernel
private theorem c237 : ok15 2043 11056 177147 = true := by decide +kernel
private theorem c238 : ok15 18427 298889 531441 = true := by decide +kernel
private theorem c239 : ok15 10235 55343 177147 = true := by decide +kernel
private theorem c240 : ok15 26619 47972 59049 = true := by decide +kernel
private theorem c241 : ok15 6139 33200 177147 = true := by decide +kernel
private theorem c242 : ok15 22523 40591 59049 = true := by decide +kernel
private theorem c243 : ok15 14331 25829 59049 = true := by decide +kernel
private theorem c244 : ok15 24571 44282 59049 = true := by decide +kernel
private theorem c245 : ok15 16379 88559 177147 = true := by decide +kernel
private theorem c246 : ok15 32763 59044 59049 = true := by decide +kernel
private theorem c247 : ok15 71 395 177147 = true := by decide +kernel
private theorem c248 : ok15 16455 29656 59049 = true := by decide +kernel
private theorem c249 : ok15 8263 14894 59049 = true := by decide +kernel
private theorem c250 : ok15 4167 22538 177147 = true := by decide +kernel
private theorem c251 : ok15 20551 37037 59049 = true := by decide +kernel
private theorem c252 : ok15 12359 200474 531441 = true := by decide +kernel
private theorem c253 : ok15 28743 155398 177147 = true := by decide +kernel
private theorem c254 : ok15 18503 33347 59049 = true := by decide +kernel
private theorem c255 : ok15 10311 55754 177147 = true := by decide +kernel
private theorem c256 : ok15 26695 48109 59049 = true := by decide +kernel
private theorem c257 : ok15 17479 31502 59049 = true := by decide +kernel
private theorem c258 : ok15 9287 50219 177147 = true := by decide +kernel
private theorem c259 : ok15 25671 46264 59049 = true := by decide +kernel
private theorem c260 : ok15 327 1777 177147 = true := by decide +kernel
private theorem c261 : ok15 16711 271052 531441 = true := by decide +kernel
private theorem c262 : ok15 8519 46064 177147 = true := by decide +kernel
private theorem c263 : ok15 24903 44879 59049 = true := by decide +kernel
private theorem c264 : ok15 4423 23921 177147 = true := by decide +kernel
private theorem c265 : ok15 20807 37498 59049 = true := by decide +kernel
private theorem c266 : ok15 12615 22736 59049 = true := by decide +kernel
private theorem c267 : ok15 2375 38546 531441 = true := by decide +kernel
private theorem c268 : ok15 18759 101422 177147 = true := by decide +kernel
private theorem c269 : ok15 10567 19045 59049 = true := by decide +kernel
private theorem c270 : ok15 26951 145709 177147 = true := by decide +kernel
private theorem c271 : ok15 6471 314927 1594323 = true := by decide +kernel
private theorem c272 : ok15 22855 370696 531441 = true := by decide +kernel
private theorem c273 : ok15 14663 237836 531441 = true := by decide +kernel
private theorem c274 : ok15 31047 167852 177147 = true := by decide +kernel
private theorem c275 : ok15 1351 2438 59049 = true := by decide +kernel
private theorem c276 : ok15 9543 17200 59049 = true := by decide +kernel
private theorem c277 : ok15 25927 140174 177147 = true := by decide +kernel
private theorem c278 : ok15 5447 88370 531441 = true := by decide +kernel
private theorem c279 : ok15 21831 118030 177147 = true := by decide +kernel
private theorem c280 : ok15 13639 24581 59049 = true := by decide +kernel
private theorem c281 : ok15 30023 162317 177147 = true := by decide +kernel
private theorem c282 : ok15 3399 18386 177147 = true := by decide +kernel
private theorem c283 : ok15 19783 35653 59049 = true := by decide +kernel
private theorem c284 : ok15 11591 20891 59049 = true := by decide +kernel
private theorem c285 : ok15 17223 31040 59049 = true := by decide +kernel
private theorem c286 : ok15 9031 48833 177147 = true := by decide +kernel
private theorem c287 : ok15 25415 45802 59049 = true := by decide +kernel
private theorem c288 : ok15 4935 26689 177147 = true := by decide +kernel
private theorem c289 : ok15 21319 345788 531441 = true := by decide +kernel
private theorem c290 : ok15 13127 70976 177147 = true := by decide +kernel
private theorem c291 : ok15 29511 53183 59049 = true := by decide +kernel
private theorem c292 : ok15 2887 5206 59049 = true := by decide +kernel
private theorem c293 : ok15 19271 104192 177147 = true := by decide +kernel
private theorem c294 : ok15 27463 49493 59049 = true := by decide +kernel
private theorem c295 : ok15 1863 3361 59049 = true := by decide +kernel
private theorem c296 : ok15 18247 98657 177147 = true := by decide +kernel
private theorem c297 : ok15 26439 47648 59049 = true := by decide +kernel
private theorem c298 : ok15 167 911 177147 = true := by decide +kernel
private theorem c299 : ok15 16551 268454 531441 = true := by decide +kernel
private theorem c300 : ok15 8359 406781 1594323 = true := by decide +kernel
private theorem c301 : ok15 24743 401314 531441 = true := by decide +kernel
private theorem c302 : ok15 4263 69164 531441 = true := by decide +kernel
private theorem c303 : ok15 20647 111628 177147 = true := by decide +kernel
private theorem c304 : ok15 12455 22447 59049 = true := by decide +kernel
private theorem c305 : ok15 28839 155915 177147 = true := by decide +kernel
private theorem c306 : ok15 2215 11983 177147 = true := by decide +kernel
private theorem c307 : ok15 18599 301670 531441 = true := by decide +kernel
private theorem c308 : ok15 10407 56270 177147 = true := by decide +kernel
private theorem c309 : ok15 26791 48281 59049 = true := by decide +kernel
private theorem c310 : ok15 6311 34127 177147 = true := by decide +kernel
private theorem c311 : ok15 22695 40900 59049 = true := by decide +kernel
private theorem c312 : ok15 14503 26138 59049 = true := by decide +kernel
private theorem c313 : ok15 5287 28592 177147 = true := by decide +kernel
private theorem c314 : ok15 21671 39055 59049 = true := by decide +kernel
private theorem c315 : ok15 13479 24293 59049 = true := by decide +kernel
private theorem c316 : ok15 3239 5840 59049 = true := by decide +kernel
private theorem c317 : ok15 11431 20602 59049 = true := by decide +kernel
private theorem c318 : ok15 27815 150380 177147 = true := by decide +kernel
private theorem c319 : ok15 7335 118988 531441 = true := by decide +kernel
private theorem c320 : ok15 23719 128236 177147 = true := by decide +kernel
private theorem c321 : ok15 15527 27983 59049 = true := by decide +kernel
private theorem c322 : ok15 31911 172523 177147 = true := by decide +kernel
private theorem c323 : ok15 4775 8608 59049 = true := by decide +kernel
private theorem c324 : ok15 21159 114398 177147 = true := by decide +kernel
private theorem c325 : ok15 29351 52895 59049 = true := by decide +kernel
private theorem c326 : ok15 19111 34442 59049 = true := by decide +kernel
private theorem c327 : ok15 10919 59039 177147 = true := by decide +kernel
private theorem c328 : ok15 27303 49204 59049 = true := by decide +kernel
private theorem c329 : ok15 6823 36895 177147 = true := by decide +kernel
private theorem c330 : ok15 23207 376406 531441 = true := by decide +kernel
private theorem c331 : ok15 15015 81182 177147 = true := by decide +kernel
private theorem c332 : ok15 31399 56585 59049 = true := by decide +kernel
private theorem c333 : ok15 3751 6763 59049 = true := by decide +kernel
private theorem c334 : ok15 20135 108863 177147 = true := by decide +kernel
private theorem c335 : ok15 28327 51050 59049 = true := by decide +kernel
private theorem c336 : ok15 19367 34904 59049 = true := by decide +kernel
private theorem c337 : ok15 11175 60425 177147 = true := by decide +kernel
private theorem c338 : ok15 27559 49666 59049 = true := by decide +kernel
private theorem c339 : ok15 1959 10601 177147 = true := by decide +kernel
private theorem c340 : ok15 18343 33058 59049 = true := by decide +kernel
private theorem c341 : ok15 10151 18296 59049 = true := by decide +kernel
private theorem c342 : ok15 6055 32744 177147 = true := by decide +kernel
private theorem c343 : ok15 22439 40439 59049 = true := by decide +kernel
private theorem c344 : ok15 14247 231092 531441 = true := by decide +kernel
private theorem c345 : ok15 30631 165604 177147 = true := by decide +kernel
private theorem c346 : ok15 20391 36749 59049 = true := by decide +kernel
private theorem c347 : ok15 12199 65960 177147 = true := by decide +kernel
private theorem c348 : ok15 28583 51511 59049 = true := by decide +kernel
private theorem c349 : ok15 103 566 177147 = true := by decide +kernel
private theorem c350 : ok15 16487 29713 59049 = true := by decide +kernel
private theorem c351 : ok15 8295 14951 59049 = true := by decide +kernel
private theorem c352 : ok15 2151 34910 531441 = true := by decide +kernel
private theorem c353 : ok15 18535 100210 177147 = true := by decide +kernel
private theorem c354 : ok15 10343 18641 59049 = true := by decide +kernel
private theorem c355 : ok15 26727 144497 177147 = true := by decide +kernel
private theorem c356 : ok15 6247 11260 59049 = true := by decide +kernel
private theorem c357 : ok15 22631 122354 177147 = true := by decide +kernel
private theorem c358 : ok15 30823 55547 59049 = true := by decide +kernel
private theorem c359 : ok15 1127 6101 177147 = true := by decide +kernel
private theorem c360 : ok15 17511 31558 59049 = true := by decide +kernel
private theorem c361 : ok15 9319 16796 59049 = true := by decide +kernel
private theorem c362 : ok15 5223 28244 177147 = true := by decide +kernel
private theorem c363 : ok15 21607 38939 59049 = true := by decide +kernel
private theorem c364 : ok15 13415 217592 531441 = true := by decide +kernel
private theorem c365 : ok15 29799 161104 177147 = true := by decide +kernel
private theorem c366 : ok15 3175 154547 1594323 = true := by decide +kernel
private theorem c367 : ok15 19559 317236 531441 = true := by decide +kernel
private theorem c368 : ok15 11367 184376 531441 = true := by decide +kernel
private theorem c369 : ok15 27751 150032 177147 = true := by decide +kernel
private theorem c370 : ok15 7271 13105 59049 = true := by decide +kernel
private theorem c371 : ok15 23655 127889 177147 = true := by decide +kernel
private theorem c372 : ok15 15463 83602 177147 = true := by decide +kernel
private theorem c373 : ok15 31847 516527 531441 = true := by decide +kernel
private theorem c374 : ok15 23143 41708 59049 = true := by decide +kernel
private theorem c375 : ok15 14951 80837 177147 = true := by decide +kernel
private theorem c376 : ok15 31335 56470 59049 = true := by decide +kernel
private theorem c377 : ok15 1639 8869 177147 = true := by decide +kernel
private theorem c378 : ok15 18023 292328 531441 = true := by decide +kernel
private theorem c379 : ok15 9831 53156 177147 = true := by decide +kernel
private theorem c380 : ok15 26215 47243 59049 = true := by decide +kernel
private theorem c381 : ok15 5735 31013 177147 = true := by decide +kernel
private theorem c382 : ok15 22119 39862 59049 = true := by decide +kernel
private theorem c383 : ok15 13927 25100 59049 = true := by decide +kernel
private theorem c384 : ok15 24167 43553 59049 = true := by decide +kernel
private theorem c385 : ok15 15975 86372 177147 = true := by decide +kernel
private theorem c386 : ok15 32359 58315 59049 = true := by decide +kernel
private theorem c387 : ok15 359 650 59049 = true := by decide +kernel
private theorem c388 : ok15 8551 15412 59049 = true := by decide +kernel
private theorem c389 : ok15 24935 134810 177147 = true := by decide +kernel
private theorem c390 : ok15 2407 4340 59049 = true := by decide +kernel
private theorem c391 : ok15 18791 101594 177147 = true := by decide +kernel
private theorem c392 : ok15 10599 57307 177147 = true := by decide +kernel
private theorem c393 : ok15 26983 437642 531441 = true := by decide +kernel
private theorem c394 : ok15 22887 41246 59049 = true := by decide +kernel
private theorem c395 : ok15 14695 79451 177147 = true := by decide +kernel
private theorem c396 : ok15 31079 56008 59049 = true := by decide +kernel
private theorem c397 : ok15 1383 2495 59049 = true := by decide +kernel
private theorem c398 : ok15 9575 17257 59049 = true := by decide +kernel
private theorem c399 : ok15 25959 140345 177147 = true := by decide +kernel
private theorem c400 : ok15 5479 88883 531441 = true := by decide +kernel
private theorem c401 : ok15 21863 118201 177147 = true := by decide +kernel
private theorem c402 : ok15 13671 24638 59049 = true := by decide +kernel
private theorem c403 : ok15 30055 162488 177147 = true := by decide +kernel
private theorem c404 : ok15 3431 55667 531441 = true := by decide +kernel
private theorem c405 : ok15 19815 107129 177147 = true := by decide +kernel
private theorem c406 : ok15 11623 188527 531441 = true := by decide +kernel
private theorem c407 : ok15 28007 1362743 1594323 = true := by decide +kernel
private theorem c408 : ok15 7527 40699 177147 = true := by decide +kernel
private theorem c409 : ok15 23911 387818 531441 = true := by decide +kernel
private theorem c410 : ok15 15719 84986 177147 = true := by decide +kernel
private theorem c411 : ok15 32103 57853 59049 = true := by decide +kernel
private theorem c412 : ok15 871 42443 1594323 = true := by decide +kernel
private theorem c413 : ok15 17255 279868 531441 = true := by decide +kernel
private theorem c414 : ok15 9063 147008 531441 = true := by decide +kernel
private theorem c415 : ok15 25447 137576 177147 = true := by decide +kernel
private theorem c416 : ok15 4967 8953 59049 = true := by decide +kernel
private theorem c417 : ok15 21351 115433 177147 = true := by decide +kernel
private theorem c418 : ok15 13159 71146 177147 = true := by decide +kernel
private theorem c419 : ok15 29543 479159 531441 = true := by decide +kernel
private theorem c420 : ok15 2919 15788 177147 = true := by decide +kernel
private theorem c421 : ok15 19303 34787 59049 = true := by decide +kernel
private theorem c422 : ok15 11111 180224 531441 = true := by decide +kernel
private theorem c423 : ok15 27495 148648 177147 = true := by decide +kernel
private theorem c424 : ok15 7015 12644 59049 = true := by decide +kernel
private theorem c425 : ok15 15207 27406 59049 = true := by decide +kernel
private theorem c426 : ok15 31591 170792 177147 = true := by decide +kernel
private theorem c427 : ok15 1895 30755 531441 = true := by decide +kernel
private theorem c428 : ok15 18279 98825 177147 = true := by decide +kernel
private theorem c429 : ok15 10087 163615 531441 = true := by decide +kernel
private theorem c430 : ok15 26471 1288007 1594323 = true := by decide +kernel
private theorem c431 : ok15 5991 32395 177147 = true := by decide +kernel
private theorem c432 : ok15 22375 362906 531441 = true := by decide +kernel
private theorem c433 : ok15 14183 76682 177147 = true := by decide +kernel
private theorem c434 : ok15 30567 55085 59049 = true := by decide +kernel
private theorem c435 : ok15 3943 191909 1594323 = true := by decide +kernel
private theorem c436 : ok15 20327 329690 531441 = true := by decide +kernel
private theorem c437 : ok15 12135 1771469 4782969 = true := by decide +kernel
private theorem c438 : ok15 28519 1387651 1594323 = true := by decide +kernel
private theorem c439 : ok15 8039 130400 531441 = true := by decide +kernel
private theorem c440 : ok15 24423 132040 177147 = true := by decide +kernel
private theorem c441 : ok15 16231 263260 531441 = true := by decide +kernel
private theorem c442 : ok15 32615 1586942 1594323 = true := by decide +kernel
private theorem c443 : ok15 18663 33635 59049 = true := by decide +kernel
private theorem c444 : ok15 10471 56618 177147 = true := by decide +kernel
private theorem c445 : ok15 26855 48397 59049 = true := by decide +kernel
private theorem c446 : ok15 1255 6794 177147 = true := by decide +kernel
private theorem c447 : ok15 17639 31789 59049 = true := by decide +kernel
private theorem c448 : ok15 9447 17027 59049 = true := by decide +kernel
private theorem c449 : ok15 5351 28937 177147 = true := by decide +kernel
private theorem c450 : ok15 21735 39170 59049 = true := by decide +kernel
private theorem c451 : ok15 13543 219671 531441 = true := by decide +kernel
private theorem c452 : ok15 29927 161797 177147 = true := by decide +kernel
private theorem c453 : ok15 19687 35480 59049 = true := by decide +kernel
private theorem c454 : ok15 11495 62153 177147 = true := by decide +kernel
private theorem c455 : ok15 27879 50242 59049 = true := by decide +kernel
private theorem c456 : ok15 743 4025 177147 = true := by decide +kernel
private theorem c457 : ok15 17127 30866 59049 = true := by decide +kernel
private theorem c458 : ok15 8935 144935 531441 = true := by decide +kernel
private theorem c459 : ok15 25319 136885 177147 = true := by decide +kernel
private theorem c460 : ok15 4839 8723 59049 = true := by decide +kernel
private theorem c461 : ok15 13031 23485 59049 = true := by decide +kernel
private theorem c462 : ok15 29415 159029 177147 = true := by decide +kernel
private theorem c463 : ok15 2791 5032 59049 = true := by decide +kernel
private theorem c464 : ok15 19175 103670 177147 = true := by decide +kernel
private theorem c465 : ok15 10983 59383 177147 = true := by decide +kernel
private theorem c466 : ok15 27367 443870 531441 = true := by decide +kernel
private theorem c467 : ok15 6887 111719 531441 = true := by decide +kernel
private theorem c468 : ok15 23271 125813 177147 = true := by decide +kernel
private theorem c469 : ok15 15079 244579 531441 = true := by decide +kernel
private theorem c470 : ok15 31463 1530899 1594323 = true := by decide +kernel
private theorem c471 : ok15 1767 3187 59049 = true := by decide +kernel
private theorem c472 : ok15 18151 98135 177147 = true := by decide +kernel
private theorem c473 : ok15 26343 47474 59049 = true := by decide +kernel
private theorem c474 : ok15 5863 10568 59049 = true := by decide +kernel
private theorem c475 : ok15 22247 120278 177147 = true := by decide +kernel
private theorem c476 : ok15 14055 75991 177147 = true := by decide +kernel
private theorem c477 : ok15 30439 493694 531441 = true := by decide +kernel
private theorem c478 : ok15 3815 6878 59049 = true := by decide +kernel
private theorem c479 : ok15 12007 21640 59049 = true := by decide +kernel
private theorem c480 : ok15 28391 153494 177147 = true := by decide +kernel
private theorem c481 : ok15 487 881 59049 = true := by decide +kernel
private theorem c482 : ok15 8679 15643 59049 = true := by decide +kernel
private theorem c483 : ok15 25063 135503 177147 = true := by decide +kernel
private theorem c484 : ok15 4583 74357 531441 = true := by decide +kernel
private theorem c485 : ok15 20967 113359 177147 = true := by decide +kernel
private theorem c486 : ok15 12775 23024 59049 = true := by decide +kernel
private theorem c487 : ok15 29159 157646 177147 = true := by decide +kernel
private theorem c488 : ok15 2535 13715 177147 = true := by decide +kernel
private theorem c489 : ok15 18919 34096 59049 = true := by decide +kernel
private theorem c490 : ok15 10727 19334 59049 = true := by decide +kernel
private theorem c491 : ok15 1511 8180 177147 = true := by decide +kernel
private theorem c492 : ok15 17895 32251 59049 = true := by decide +kernel
private theorem c493 : ok15 9703 17489 59049 = true := by decide +kernel
private theorem c494 : ok15 4303 23273 177147 = true := by decide +kernel
private theorem c495 : ok15 20687 37282 59049 = true := by decide +kernel
private theorem c496 : ok15 12495 22520 59049 = true := by decide +kernel
private theorem c497 : ok15 2255 4067 59049 = true := by decide +kernel
private theorem c498 : ok15 10447 18829 59049 = true := by decide +kernel
private theorem c499 : ok15 26831 145061 177147 = true := by decide +kernel
private theorem c500 : ok15 6351 103031 531441 = true := by decide +kernel
private theorem c501 : ok15 22735 122917 177147 = true := by decide +kernel
private theorem c502 : ok15 14543 26210 59049 = true := by decide +kernel
private theorem c503 : ok15 30927 167204 177147 = true := by decide +kernel
private theorem c504 : ok15 3279 17738 177147 = true := by decide +kernel
private theorem c505 : ok15 19663 35437 59049 = true := by decide +kernel
private theorem c506 : ok15 11471 20675 59049 = true := by decide +kernel
private theorem c507 : ok15 4815 8680 59049 = true := by decide +kernel
private theorem c508 : ok15 21199 114614 177147 = true := by decide +kernel
private theorem c509 : ok15 29391 52967 59049 = true := by decide +kernel
private theorem c510 : ok15 19151 34514 59049 = true := by decide +kernel
private theorem c511 : ok15 10959 59255 177147 = true := by decide +kernel
private theorem c512 : ok15 27343 49276 59049 = true := by decide +kernel
private theorem c513 : ok15 6863 37111 177147 = true := by decide +kernel
private theorem c514 : ok15 23247 377054 531441 = true := by decide +kernel
private theorem c515 : ok15 15055 81398 177147 = true := by decide +kernel
private theorem c516 : ok15 31439 56657 59049 = true := by decide +kernel
private theorem c517 : ok15 1743 28295 531441 = true := by decide +kernel
private theorem c518 : ok15 18127 98005 177147 = true := by decide +kernel
private theorem c519 : ok15 9935 17906 59049 = true := by decide +kernel
private theorem c520 : ok15 26319 142292 177147 = true := by decide +kernel
private theorem c521 : ok15 5839 10525 59049 = true := by decide +kernel
private theorem c522 : ok15 22223 120149 177147 = true := by decide +kernel
private theorem c523 : ok15 30415 54812 59049 = true := by decide +kernel
private theorem c524 : ok15 3791 20503 177147 = true := by decide +kernel
private theorem c525 : ok15 20175 327230 531441 = true := by decide +kernel
private theorem c526 : ok15 11983 64790 177147 = true := by decide +kernel
private theorem c527 : ok15 28367 51121 59049 = true := by decide +kernel
private theorem c528 : ok15 7887 127939 531441 = true := by decide +kernel
private theorem c529 : ok15 24271 1180979 1594323 = true := by decide +kernel
private theorem c530 : ok15 16079 86933 177147 = true := by decide +kernel
private theorem c531 : ok15 32463 526520 531441 = true := by decide +kernel
private theorem c532 : ok15 2511 4529 59049 = true := by decide +kernel
private theorem c533 : ok15 10703 19291 59049 = true := by decide +kernel
private theorem c534 : ok15 27087 146447 177147 = true := by decide +kernel
private theorem c535 : ok15 1487 2683 59049 = true := by decide +kernel
private theorem c536 : ok15 17871 96623 177147 = true := by decide +kernel
private theorem c537 : ok15 26063 46970 59049 = true := by decide +kernel
private theorem c538 : ok15 5583 10064 59049 = true := by decide +kernel
private theorem c539 : ok15 21967 118766 177147 = true := by decide +kernel
private theorem c540 : ok15 13775 74479 177147 = true := by decide +kernel
private theorem c541 : ok15 30159 489158 531441 = true := by decide +kernel
private theorem c542 : ok15 3535 6374 59049 = true := by decide +kernel
private theorem c543 : ok15 11727 21136 59049 = true := by decide +kernel
private theorem c544 : ok15 28111 151982 177147 = true := by decide +kernel
private theorem c545 : ok15 47 263 177147 = true := by decide +kernel
private theorem c546 : ok15 16431 29612 59049 = true := by decide +kernel
private theorem c547 : ok15 8239 133649 531441 = true := by decide +kernel
private theorem c548 : ok15 24623 133123 177147 = true := by decide +kernel
private theorem c549 : ok15 4143 7469 59049 = true := by decide +kernel
private theorem c550 : ok15 12335 22231 59049 = true := by decide +kernel
private theorem c551 : ok15 28719 155267 177147 = true := by decide +kernel
private theorem c552 : ok15 6191 33479 177147 = true := by decide +kernel
private theorem c553 : ok15 22575 40684 59049 = true := by decide +kernel
private theorem c554 : ok15 14383 25922 59049 = true := by decide +kernel
private theorem c555 : ok15 5167 27944 177147 = true := by decide +kernel
private theorem c556 : ok15 21551 38839 59049 = true := by decide +kernel
private theorem c557 : ok15 13359 24077 59049 = true := by decide +kernel
private theorem c558 : ok15 559 1010 59049 = true := by decide +kernel
private theorem c559 : ok15 16943 91604 177147 = true := by decide +kernel
private theorem c560 : ok15 8751 47317 177147 = true := by decide +kernel
private theorem c561 : ok15 25135 407672 531441 = true := by decide +kernel
private theorem c562 : ok15 21039 37916 59049 = true := by decide +kernel
private theorem c563 : ok15 12847 69461 177147 = true := by decide +kernel
private theorem c564 : ok15 29231 52678 59049 = true := by decide +kernel
private theorem c565 : ok15 6703 12082 59049 = true := by decide +kernel
private theorem c566 : ok15 23087 124820 177147 = true := by decide +kernel
private theorem c567 : ok15 31279 56369 59049 = true := by decide +kernel
private theorem c568 : ok15 1583 25697 531441 = true := by decide +kernel
private theorem c569 : ok15 17967 97139 177147 = true := by decide +kernel
private theorem c570 : ok15 9775 158557 531441 = true := by decide +kernel
private theorem c571 : ok15 26159 1272833 1594323 = true := by decide +kernel
private theorem c572 : ok15 5679 30709 177147 = true := by decide +kernel
private theorem c573 : ok15 22063 357848 531441 = true := by decide +kernel
private theorem c574 : ok15 13871 74996 177147 = true := by decide +kernel
private theorem c575 : ok15 30255 54523 59049 = true := by decide +kernel
private theorem c576 : ok15 3631 58913 531441 = true := by decide +kernel
private theorem c577 : ok15 20015 108211 177147 = true := by decide +kernel
private theorem c578 : ok15 11823 21308 59049 = true := by decide +kernel
private theorem c579 : ok15 28207 152498 177147 = true := by decide +kernel
private theorem c580 : ok15 7727 13927 59049 = true := by decide +kernel
private theorem c581 : ok15 24111 130355 177147 = true := by decide +kernel
private theorem c582 : ok15 32303 58214 59049 = true := by decide +kernel
private theorem c583 : ok15 4399 7931 59049 = true := by decide +kernel
private theorem c584 : ok15 12591 22693 59049 = true := by decide +kernel
private theorem c585 : ok15 28975 156653 177147 = true := by decide +kernel
private theorem c586 : ok15 5423 9776 59049 = true := by decide +kernel
private theorem c587 : ok15 13615 24538 59049 = true := by decide +kernel
private theorem c588 : ok15 29999 162188 177147 = true := by decide +kernel
private theorem c589 : ok15 3375 6085 59049 = true := by decide +kernel
private theorem c590 : ok15 19759 106829 177147 = true := by decide +kernel
private theorem c591 : ok15 27951 50372 59049 = true := by decide +kernel
private theorem c592 : ok15 7471 13466 59049 = true := by decide +kernel
private theorem c593 : ok15 23855 128972 177147 = true := by decide +kernel
private theorem c594 : ok15 15663 84685 177147 = true := by decide +kernel
private theorem c595 : ok15 32047 519776 531441 = true := by decide +kernel
private theorem c596 : ok15 111 1822 531441 = true := by decide +kernel
private theorem c597 : ok15 16495 802628 1594323 = true := by decide +kernel
private theorem c598 : ok15 8303 44894 177147 = true := by decide +kernel
private theorem c599 : ok15 24687 400403 531441 = true := by decide +kernel
private theorem c600 : ok15 4207 22751 177147 = true := by decide +kernel
private theorem c601 : ok15 20591 37108 59049 = true := by decide +kernel
private theorem c602 : ok15 12399 201113 531441 = true := by decide +kernel
private theorem c603 : ok15 28783 155611 177147 = true := by decide +kernel
private theorem c604 : ok15 2159 3893 59049 = true := by decide +kernel
private theorem c605 : ok15 18543 100253 177147 = true := by decide +kernel
private theorem c606 : ok15 10351 55966 177147 = true := by decide +kernel
private theorem c607 : ok15 26735 433619 531441 = true := by decide +kernel
private theorem c608 : ok15 22639 40799 59049 = true := by decide +kernel
private theorem c609 : ok15 14447 78110 177147 = true := by decide +kernel
private theorem c610 : ok15 30831 55561 59049 = true := by decide +kernel
private theorem c611 : ok15 21615 38954 59049 = true := by decide +kernel
private theorem c612 : ok15 13423 72575 177147 = true := by decide +kernel
private theorem c613 : ok15 29807 53716 59049 = true := by decide +kernel
private theorem c614 : ok15 3183 17216 177147 = true := by decide +kernel
private theorem c615 : ok15 19567 35263 59049 = true := by decide +kernel
private theorem c616 : ok15 11375 20501 59049 = true := by decide +kernel
private theorem c617 : ok15 7279 39359 177147 = true := by decide +kernel
private theorem c618 : ok15 23663 42644 59049 = true := by decide +kernel
private theorem c619 : ok15 15471 250937 531441 = true := by decide +kernel
private theorem c620 : ok15 31855 172219 177147 = true := by decide +kernel
private theorem c621 : ok15 4719 8507 59049 = true := by decide +kernel
private theorem c622 : ok15 12911 23269 59049 = true := by decide +kernel
private theorem c623 : ok15 29295 158381 177147 = true := by decide +kernel
private theorem c624 : ok15 2671 4816 59049 = true := by decide +kernel
private theorem c625 : ok15 19055 103022 177147 = true := by decide +kernel
private theorem c626 : ok15 27247 49103 59049 = true := by decide +kernel
private theorem c627 : ok15 6767 12197 59049 = true := by decide +kernel
private theorem c628 : ok15 23151 125165 177147 = true := by decide +kernel
private theorem c629 : ok15 14959 80878 177147 = true := by decide +kernel
private theorem c630 : ok15 31343 508355 531441 = true := by decide +kernel
private theorem c631 : ok15 3695 6662 59049 = true := by decide +kernel
private theorem c632 : ok15 11887 21424 59049 = true := by decide +kernel
private theorem c633 : ok15 28271 152846 177147 = true := by decide +kernel
private theorem c634 : ok15 2927 5278 59049 = true := by decide +kernel
private theorem c635 : ok15 19311 104408 177147 = true := by decide +kernel
private theorem c636 : ok15 27503 49565 59049 = true := by decide +kernel
private theorem c637 : ok15 18287 32957 59049 = true := by decide +kernel
private theorem c638 : ok15 10095 54584 177147 = true := by decide +kernel
private theorem c639 : ok15 26479 47719 59049 = true := by decide +kernel
private theorem c640 : ok15 5999 32440 177147 = true := by decide +kernel
private theorem c641 : ok15 22383 363041 531441 = true := by decide +kernel
private theorem c642 : ok15 14191 76727 177147 = true := by decide +kernel
private theorem c643 : ok15 30575 55100 59049 = true := by decide +kernel
private theorem c644 : ok15 3951 7123 59049 = true := by decide +kernel
private theorem c645 : ok15 20335 109943 177147 = true := by decide +kernel
private theorem c646 : ok15 28527 51410 59049 = true := by decide +kernel
private theorem c647 : ok15 239 433 59049 = true := by decide +kernel
private theorem c648 : ok15 16623 89873 177147 = true := by decide +kernel
private theorem c649 : ok15 24815 44720 59049 = true := by decide +kernel
private theorem c650 : ok15 4335 7814 59049 = true := by decide +kernel
private theorem c651 : ok15 20719 112016 177147 = true := by decide +kernel
private theorem c652 : ok15 12527 67729 177147 = true := by decide +kernel
private theorem c653 : ok15 28911 468908 531441 = true := by decide +kernel
private theorem c654 : ok15 2287 37111 531441 = true := by decide +kernel
private theorem c655 : ok15 18671 908495 1594323 = true := by decide +kernel
private theorem c656 : ok15 10479 56657 177147 = true := by decide +kernel
private theorem c657 : ok15 26863 435692 531441 = true := by decide +kernel
private theorem c658 : ok15 6383 34514 177147 = true := by decide +kernel
private theorem c659 : ok15 22767 41029 59049 = true := by decide +kernel
private theorem c660 : ok15 14575 236402 531441 = true := by decide +kernel
private theorem c661 : ok15 30959 167374 177147 = true := by decide +kernel
private theorem c662 : ok15 1263 20503 531441 = true := by decide +kernel
private theorem c663 : ok15 17647 858671 1594323 = true := by decide +kernel
private theorem c664 : ok15 9455 51121 177147 = true := by decide +kernel
private theorem c665 : ok15 25839 419084 531441 = true := by decide +kernel
private theorem c666 : ok15 5359 86933 531441 = true := by decide +kernel
private theorem c667 : ok15 21743 1057961 1594323 = true := by decide +kernel
private theorem c668 : ok15 13551 659380 1594323 = true := by decide +kernel
private theorem c669 : ok15 29935 4369625 4782969 = true := by decide +kernel
private theorem c670 : ok15 3311 17906 177147 = true := by decide +kernel
private theorem c671 : ok15 19695 319439 531441 = true := by decide +kernel
private theorem c672 : ok15 11503 559736 1594323 = true := by decide +kernel
private theorem c673 : ok15 27887 452299 531441 = true := by decide +kernel
private theorem c674 : ok15 7407 120149 531441 = true := by decide +kernel
private theorem c675 : ok15 23791 128623 177147 = true := by decide +kernel
private theorem c676 : ok15 15599 28112 59049 = true := by decide +kernel
private theorem c677 : ok15 31983 172910 177147 = true := by decide +kernel
private theorem c678 : ok15 751 4067 177147 = true := by decide +kernel
private theorem c679 : ok15 17135 30880 59049 = true := by decide +kernel
private theorem c680 : ok15 8943 145061 531441 = true := by decide +kernel
private theorem c681 : ok15 25327 136927 177147 = true := by decide +kernel
private theorem c682 : ok15 4847 26210 177147 = true := by decide +kernel
private theorem c683 : ok15 21231 344351 531441 = true := by decide +kernel
private theorem c684 : ok15 13039 634472 1594323 = true := by decide +kernel
private theorem c685 : ok15 29423 477211 531441 = true := by decide +kernel
private theorem c686 : ok15 19183 34571 59049 = true := by decide +kernel
private theorem c687 : ok15 10991 59426 177147 = true := by decide +kernel
private theorem c688 : ok15 27375 49333 59049 = true := by decide +kernel
private theorem c689 : ok15 6895 37282 177147 = true := by decide +kernel
private theorem c690 : ok15 23279 377567 531441 = true := by decide +kernel
private theorem c691 : ok15 15087 81569 177147 = true := by decide +kernel
private theorem c692 : ok15 31471 56714 59049 = true := by decide +kernel
private theorem c693 : ok15 18159 32726 59049 = true := by decide +kernel
private theorem c694 : ok15 9967 53891 177147 = true := by decide +kernel
private theorem c695 : ok15 26351 47488 59049 = true := by decide +kernel
private theorem c696 : ok15 3823 20675 177147 = true := by decide +kernel
private theorem c697 : ok15 20207 36416 59049 = true := by decide +kernel
private theorem c698 : ok15 12015 194885 531441 = true := by decide +kernel
private theorem c699 : ok15 28399 153535 177147 = true := by decide +kernel
private theorem c700 : ok15 7919 14273 59049 = true := by decide +kernel
private theorem c701 : ok15 16111 29035 59049 = true := by decide +kernel
private theorem c702 : ok15 32495 175679 177147 = true := by decide +kernel
private theorem c703 : ok15 495 2683 177147 = true := by decide +kernel
private theorem c704 : ok15 16879 273770 531441 = true := by decide +kernel
private theorem c705 : ok15 8687 46970 177147 = true := by decide +kernel
private theorem c706 : ok15 25071 45181 59049 = true := by decide +kernel
private theorem c707 : ok15 4591 74479 531441 = true := by decide +kernel
private theorem c708 : ok15 20975 1020599 1594323 = true := by decide +kernel
private theorem c709 : ok15 12783 69113 177147 = true := by decide +kernel
private theorem c710 : ok15 29167 473060 531441 = true := by decide +kernel
private theorem c711 : ok15 2543 4585 59049 = true := by decide +kernel
private theorem c712 : ok15 18927 102329 177147 = true := by decide +kernel
private theorem c713 : ok15 27119 48872 59049 = true := by decide +kernel
private theorem c714 : ok15 6639 11966 59049 = true := by decide +kernel
private theorem c715 : ok15 23023 124472 177147 = true := by decide +kernel
private theorem c716 : ok15 14831 80185 177147 = true := by decide +kernel
private theorem c717 : ok15 31215 506276 531441 = true := by decide +kernel
private theorem c718 : ok15 1519 2740 59049 = true := by decide +kernel
private theorem c719 : ok15 17903 96794 177147 = true := by decide +kernel
private theorem c720 : ok15 26095 47027 59049 = true := by decide +kernel
private theorem c721 : ok15 3567 19291 177147 = true := by decide +kernel
private theorem c722 : ok15 19951 323594 531441 = true := by decide +kernel
private theorem c723 : ok15 11759 63578 177147 = true := by decide +kernel
private theorem c724 : ok15 28143 50717 59049 = true := by decide +kernel
private theorem c725 : ok15 7663 41435 177147 = true := by decide +kernel
private theorem c726 : ok15 24047 43336 59049 = true := by decide +kernel
private theorem c727 : ok15 15855 28574 59049 = true := by decide +kernel
private theorem c728 : ok15 1007 5453 177147 = true := by decide +kernel
private theorem c729 : ok15 17391 31342 59049 = true := by decide +kernel
private theorem c730 : ok15 9199 16580 59049 = true := by decide +kernel
private theorem c731 : ok15 3055 49571 531441 = true := by decide +kernel
private theorem c732 : ok15 19439 105097 177147 = true := by decide +kernel
private theorem c733 : ok15 11247 20270 59049 = true := by decide +kernel
private theorem c734 : ok15 27631 149384 177147 = true := by decide +kernel
private theorem c735 : ok15 7151 12889 59049 = true := by decide +kernel
private theorem c736 : ok15 23535 127241 177147 = true := by decide +kernel
private theorem c737 : ok15 31727 57176 59049 = true := by decide +kernel
private theorem c738 : ok15 8175 14735 59049 = true := by decide +kernel
private theorem c739 : ok15 16367 29497 59049 = true := by decide +kernel
private theorem c740 : ok15 32751 177065 177147 = true := by decide +kernel
private theorem c741 : ok15 31 175 177147 = true := by decide +kernel
private theorem c742 : ok15 16415 266246 531441 = true := by decide +kernel
private theorem c743 : ok15 8223 44462 177147 = true := by decide +kernel
private theorem c744 : ok15 24607 44345 59049 = true := by decide +kernel
private theorem c745 : ok15 4127 22319 177147 = true := by decide +kernel
private theorem c746 : ok15 20511 36964 59049 = true := by decide +kernel
private theorem c747 : ok15 12319 22202 59049 = true := by decide +kernel
private theorem c748 : ok15 22559 40655 59049 = true := by decide +kernel
private theorem c749 : ok15 14367 77678 177147 = true := by decide +kernel
private theorem c750 : ok15 30751 55417 59049 = true := by decide +kernel
private theorem c751 : ok15 1055 17131 531441 = true := by decide +kernel
private theorem c752 : ok15 17439 848555 1594323 = true := by decide +kernel
private theorem c753 : ok15 9247 49997 177147 = true := by decide +kernel
private theorem c754 : ok15 25631 415712 531441 = true := by decide +kernel
private theorem c755 : ok15 5151 27854 177147 = true := by decide +kernel
private theorem c756 : ok15 21535 38809 59049 = true := by decide +kernel
private theorem c757 : ok15 13343 216422 531441 = true := by decide +kernel
private theorem c758 : ok15 29727 160714 177147 = true := by decide +kernel
private theorem c759 : ok15 3103 5594 59049 = true := by decide +kernel
private theorem c760 : ok15 19487 105356 177147 = true := by decide +kernel
private theorem c761 : ok15 11295 61069 177147 = true := by decide +kernel
private theorem c762 : ok15 27679 448928 531441 = true := by decide +kernel
private theorem c763 : ok15 23583 42500 59049 = true := by decide +kernel
private theorem c764 : ok15 15391 83213 177147 = true := by decide +kernel
private theorem c765 : ok15 31775 57262 59049 = true := by decide +kernel
private theorem c766 : ok15 4639 8363 59049 = true := by decide +kernel
private theorem c767 : ok15 12831 23125 59049 = true := by decide +kernel
private theorem c768 : ok15 29215 157949 177147 = true := by decide +kernel
private theorem c769 : ok15 5663 10208 59049 = true := by decide +kernel
private theorem c770 : ok15 13855 24970 59049 = true := by decide +kernel
private theorem c771 : ok15 30239 163484 177147 = true := by decide +kernel
private theorem c772 : ok15 3615 6517 59049 = true := by decide +kernel
private theorem c773 : ok15 19999 108125 177147 = true := by decide +kernel
private theorem c774 : ok15 28191 50804 59049 = true := by decide +kernel
private theorem c775 : ok15 7711 13898 59049 = true := by decide +kernel
private theorem c776 : ok15 24095 130268 177147 = true := by decide +kernel
private theorem c777 : ok15 15903 85981 177147 = true := by decide +kernel
private theorem c778 : ok15 32287 523664 531441 = true := by decide +kernel
private theorem c779 : ok15 4895 8824 59049 = true := by decide +kernel
private theorem c780 : ok15 21279 115046 177147 = true := by decide +kernel
private theorem c781 : ok15 29471 53111 59049 = true := by decide +kernel
private theorem c782 : ok15 19231 34658 59049 = true := by decide +kernel
private theorem c783 : ok15 11039 59687 177147 = true := by decide +kernel
private theorem c784 : ok15 27423 49420 59049 = true := by decide +kernel
private theorem c785 : ok15 6943 37543 177147 = true := by decide +kernel
private theorem c786 : ok15 23327 378350 531441 = true := by decide +kernel
private theorem c787 : ok15 15135 81830 177147 = true := by decide +kernel
private theorem c788 : ok15 31519 56801 59049 = true := by decide +kernel
private theorem c789 : ok15 3871 6979 59049 = true := by decide +kernel
private theorem c790 : ok15 20255 109511 177147 = true := by decide +kernel
private theorem c791 : ok15 28447 51266 59049 = true := by decide +kernel
private theorem c792 : ok15 159 866 177147 = true := by decide +kernel
private theorem c793 : ok15 16543 29813 59049 = true := by decide +kernel
private theorem c794 : ok15 8351 135458 531441 = true := by decide +kernel
private theorem c795 : ok15 24735 133726 177147 = true := by decide +kernel
private theorem c796 : ok15 4255 23009 177147 = true := by decide +kernel
private theorem c797 : ok15 20639 334748 531441 = true := by decide +kernel
private theorem c798 : ok15 12447 605663 1594323 = true := by decide +kernel
private theorem c799 : ok15 28831 467608 531441 = true := by decide +kernel
private theorem c800 : ok15 2207 35812 531441 = true := by decide +kernel
private theorem c801 : ok15 18591 904598 1594323 = true := by decide +kernel
private theorem c802 : ok15 10399 56224 177147 = true := by decide +kernel
private theorem c803 : ok15 26783 434393 531441 = true := by decide +kernel
private theorem c804 : ok15 6303 102242 531441 = true := by decide +kernel
private theorem c805 : ok15 22687 1103888 1594323 = true := by decide +kernel
private theorem c806 : ok15 14495 705307 1594323 = true := by decide +kernel
private theorem c807 : ok15 30879 4507406 4782969 = true := by decide +kernel
private theorem c808 : ok15 1183 2134 59049 = true := by decide +kernel
private theorem c809 : ok15 17567 94976 177147 = true := by decide +kernel
private theorem c810 : ok15 25759 46421 59049 = true := by decide +kernel
private theorem c811 : ok15 5279 9515 59049 = true := by decide +kernel
private theorem c812 : ok15 21663 117119 177147 = true := by decide +kernel
private theorem c813 : ok15 13471 72832 177147 = true := by decide +kernel
private theorem c814 : ok15 29855 484217 531441 = true := by decide +kernel
private theorem c815 : ok15 3231 52420 531441 = true := by decide +kernel
private theorem c816 : ok15 19615 954422 1594323 = true := by decide +kernel
private theorem c817 : ok15 11423 61760 177147 = true := by decide +kernel
private theorem c818 : ok15 27807 451001 531441 = true := by decide +kernel
private theorem c819 : ok15 7327 39617 177147 = true := by decide +kernel
private theorem c820 : ok15 23711 42730 59049 = true := by decide +kernel
private theorem c821 : ok15 15519 251711 531441 = true := by decide +kernel
private theorem c822 : ok15 31903 172477 177147 = true := by decide +kernel
private theorem c823 : ok15 671 3635 177147 = true := by decide +kernel
private theorem c824 : ok15 17055 30736 59049 = true := by decide +kernel
private theorem c825 : ok15 8863 15974 59049 = true := by decide +kernel
private theorem c826 : ok15 4767 25778 177147 = true := by decide +kernel
private theorem c827 : ok15 21151 38117 59049 = true := by decide +kernel
private theorem c828 : ok15 12959 210194 531441 = true := by decide +kernel
private theorem c829 : ok15 29343 158638 177147 = true := by decide +kernel
private theorem c830 : ok15 19103 34427 59049 = true := by decide +kernel
private theorem c831 : ok15 10911 58994 177147 = true := by decide +kernel
private theorem c832 : ok15 27295 49189 59049 = true := by decide +kernel
private theorem c833 : ok15 1695 9170 177147 = true := by decide +kernel
private theorem c834 : ok15 18079 32581 59049 = true := by decide +kernel
private theorem c835 : ok15 9887 160370 531441 = true := by decide +kernel
private theorem c836 : ok15 26271 142030 177147 = true := by decide +kernel
private theorem c837 : ok15 5791 31313 177147 = true := by decide +kernel
private theorem c838 : ok15 22175 359660 531441 = true := by decide +kernel
private theorem c839 : ok15 13983 680399 1594323 = true := by decide +kernel
private theorem c840 : ok15 30367 492520 531441 = true := by decide +kernel
private theorem c841 : ok15 20127 36272 59049 = true := by decide +kernel
private theorem c842 : ok15 11935 64529 177147 = true := by decide +kernel
private theorem c843 : ok15 28319 51034 59049 = true := by decide +kernel
private theorem c844 : ok15 7839 42385 177147 = true := by decide +kernel
private theorem c845 : ok15 24223 392876 531441 = true := by decide +kernel
private theorem c846 : ok15 16031 86672 177147 = true := by decide +kernel
private theorem c847 : ok15 32415 58415 59049 = true := by decide +kernel
private theorem c848 : ok15 16799 30275 59049 = true := by decide +kernel
private theorem c849 : ok15 8607 46538 177147 = true := by decide +kernel
private theorem c850 : ok15 24991 45037 59049 = true := by decide +kernel
private theorem c851 : ok15 4511 24394 177147 = true := by decide +kernel
private theorem c852 : ok15 20895 338903 531441 = true := by decide +kernel
private theorem c853 : ok15 12703 68681 177147 = true := by decide +kernel
private theorem c854 : ok15 29087 52418 59049 = true := by decide +kernel
private theorem c855 : ok15 2463 4441 59049 = true := by decide +kernel
private theorem c856 : ok15 18847 101897 177147 = true := by decide +kernel
private theorem c857 : ok15 27039 48728 59049 = true := by decide +kernel
private theorem c858 : ok15 1439 7786 177147 = true := by decide +kernel
private theorem c859 : ok15 17823 289079 531441 = true := by decide +kernel
private theorem c860 : ok15 9631 52073 177147 = true := by decide +kernel
private theorem c861 : ok15 26015 46882 59049 = true := by decide +kernel
private theorem c862 : ok15 5535 89788 531441 = true := by decide +kernel
private theorem c863 : ok15 21919 1066526 1594323 = true := by decide +kernel
private theorem c864 : ok15 13727 74216 177147 = true := by decide +kernel
private theorem c865 : ok15 30111 488369 531441 = true := by decide +kernel
private theorem c866 : ok15 3487 6286 59049 = true := by decide +kernel
private theorem c867 : ok15 19871 107432 177147 = true := by decide +kernel
private theorem c868 : ok15 28063 50573 59049 = true := by decide +kernel
private theorem c869 : ok15 7583 13667 59049 = true := by decide +kernel
private theorem c870 : ok15 23967 129575 177147 = true := by decide +kernel
private theorem c871 : ok15 15775 85288 177147 = true := by decide +kernel
private theorem c872 : ok15 32159 521585 531441 = true := by decide +kernel
private theorem c873 : ok15 927 5021 177147 = true := by decide +kernel
private theorem c874 : ok15 17311 31198 59049 = true := by decide +kernel
private theorem c875 : ok15 9119 16436 59049 = true := by decide +kernel
private theorem c876 : ok15 1951 10556 177147 = true := by decide +kernel
private theorem c877 : ok15 18335 33043 59049 = true := by decide +kernel
private theorem c878 : ok15 10143 18281 59049 = true := by decide +kernel
private theorem c879 : ok15 3999 64880 531441 = true := by decide +kernel
private theorem c880 : ok15 20383 110200 177147 = true := by decide +kernel
private theorem c881 : ok15 12191 21971 59049 = true := by decide +kernel
private theorem c882 : ok15 28575 154487 177147 = true := by decide +kernel
private theorem c883 : ok15 8095 14590 59049 = true := by decide +kernel
private theorem c884 : ok15 24479 132344 177147 = true := by decide +kernel
private theorem c885 : ok15 32671 58877 59049 = true := by decide +kernel
private theorem c886 : ok15 223 3644 531441 = true := by decide +kernel
private theorem c887 : ok15 16607 89788 177147 = true := by decide +kernel
private theorem c888 : ok15 8415 15167 59049 = true := by decide +kernel
private theorem c889 : ok15 24799 134075 177147 = true := by decide +kernel
private theorem c890 : ok15 4319 7786 59049 = true := by decide +kernel
private theorem c891 : ok15 20703 111932 177147 = true := by decide +kernel
private theorem c892 : ok15 28895 52073 59049 = true := by decide +kernel
private theorem c893 : ok15 6367 11477 59049 = true := by decide +kernel
private theorem c894 : ok15 14559 26239 59049 = true := by decide +kernel
private theorem c895 : ok15 30943 167291 177147 = true := by decide +kernel
private theorem c896 : ok15 5343 9632 59049 = true := by decide +kernel
private theorem c897 : ok15 13535 24394 59049 = true := by decide +kernel
private theorem c898 : ok15 29919 161756 177147 = true := by decide +kernel
private theorem c899 : ok15 479 866 59049 = true := by decide +kernel
private theorem c900 : ok15 8671 15628 59049 = true := by decide +kernel
private theorem c901 : ok15 25055 135458 177147 = true := by decide +kernel
private theorem c902 : ok15 4575 74222 531441 = true := by decide +kernel
private theorem c903 : ok15 20959 113314 177147 = true := by decide +kernel
private theorem c904 : ok15 12767 23009 59049 = true := by decide +kernel
private theorem c905 : ok15 29151 157601 177147 = true := by decide +kernel
private theorem c906 : ok15 2527 41006 531441 = true := by decide +kernel
private theorem c907 : ok15 18911 102242 177147 = true := by decide +kernel
private theorem c908 : ok15 10719 173866 531441 = true := by decide +kernel
private theorem c909 : ok15 27103 1318760 1594323 = true := by decide +kernel
private theorem c910 : ok15 6623 35812 177147 = true := by decide +kernel
private theorem c911 : ok15 23007 373157 531441 = true := by decide +kernel
private theorem c912 : ok15 14815 80099 177147 = true := by decide +kernel
private theorem c913 : ok15 31199 56224 59049 = true := by decide +kernel
private theorem c914 : ok15 1503 2711 59049 = true := by decide +kernel
private theorem c915 : ok15 17887 96707 177147 = true := by decide +kernel
private theorem c916 : ok15 9695 52420 177147 = true := by decide +kernel
private theorem c917 : ok15 26079 422981 531441 = true := by decide +kernel
private theorem c918 : ok15 21983 39617 59049 = true := by decide +kernel
private theorem c919 : ok15 13791 74564 177147 = true := by decide +kernel
private theorem c920 : ok15 30175 54379 59049 = true := by decide +kernel
private theorem c921 : ok15 7647 13783 59049 = true := by decide +kernel
private theorem c922 : ok15 24031 129923 177147 = true := by decide +kernel
private theorem c923 : ok15 32223 58070 59049 = true := by decide +kernel
private theorem c924 : ok15 991 5366 177147 = true := by decide +kernel
private theorem c925 : ok15 17375 31313 59049 = true := by decide +kernel
private theorem c926 : ok15 9183 148958 531441 = true := by decide +kernel
private theorem c927 : ok15 25567 138226 177147 = true := by decide +kernel
private theorem c928 : ok15 5087 9170 59049 = true := by decide +kernel
private theorem c929 : ok15 13279 23932 59049 = true := by decide +kernel
private theorem c930 : ok15 29663 160370 177147 = true := by decide +kernel
private theorem c931 : ok15 7135 38582 177147 = true := by decide +kernel
private theorem c932 : ok15 23519 42385 59049 = true := by decide +kernel
private theorem c933 : ok15 15327 27623 59049 = true := by decide +kernel
private theorem c934 : ok15 6111 33047 177147 = true := by decide +kernel
private theorem c935 : ok15 22495 40540 59049 = true := by decide +kernel
private theorem c936 : ok15 14303 25778 59049 = true := by decide +kernel
private theorem c937 : ok15 63 350 177147 = true := by decide +kernel
private theorem c938 : ok15 16447 29641 59049 = true := by decide +kernel
private theorem c939 : ok15 8255 14879 59049 = true := by decide +kernel
private theorem c940 : ok15 2111 34262 531441 = true := by decide +kernel
private theorem c941 : ok15 18495 99994 177147 = true := by decide +kernel
private theorem c942 : ok15 10303 18569 59049 = true := by decide +kernel
private theorem c943 : ok15 26687 144281 177147 = true := by decide +kernel
private theorem c944 : ok15 6207 11188 59049 = true := by decide +kernel
private theorem c945 : ok15 22591 122138 177147 = true := by decide +kernel
private theorem c946 : ok15 30783 55475 59049 = true := by decide +kernel
private theorem c947 : ok15 7231 13034 59049 = true := by decide +kernel
private theorem c948 : ok15 15423 27796 59049 = true := by decide +kernel
private theorem c949 : ok15 31807 171962 177147 = true := by decide +kernel
private theorem c950 : ok15 319 577 59049 = true := by decide +kernel
private theorem c951 : ok15 16703 90305 177147 = true := by decide +kernel
private theorem c952 : ok15 8511 46018 177147 = true := by decide +kernel
private theorem c953 : ok15 24895 403775 531441 = true := by decide +kernel
private theorem c954 : ok15 4415 71624 531441 = true := by decide +kernel
private theorem c955 : ok15 20799 112448 177147 = true := by decide +kernel
private theorem c956 : ok15 12607 204484 531441 = true := by decide +kernel
private theorem c957 : ok15 28991 1410614 1594323 = true := by decide +kernel
private theorem c958 : ok15 2367 4268 59049 = true := by decide +kernel
private theorem c959 : ok15 10559 19030 59049 = true := by decide +kernel
private theorem c960 : ok15 26943 145664 177147 = true := by decide +kernel
private theorem c961 : ok15 6463 104840 531441 = true := by decide +kernel
private theorem c962 : ok15 22847 123520 177147 = true := by decide +kernel
private theorem c963 : ok15 14655 26411 59049 = true := by decide +kernel
private theorem c964 : ok15 31039 167807 177147 = true := by decide +kernel
private theorem c965 : ok15 1343 2423 59049 = true := by decide +kernel
private theorem c966 : ok15 9535 17185 59049 = true := by decide +kernel
private theorem c967 : ok15 25919 140129 177147 = true := by decide +kernel
private theorem c968 : ok15 3391 6113 59049 = true := by decide +kernel
private theorem c969 : ok15 19775 106913 177147 = true := by decide +kernel
private theorem c970 : ok15 11583 62626 177147 = true := by decide +kernel
private theorem c971 : ok15 27967 453599 531441 = true := by decide +kernel
private theorem c972 : ok15 23871 43019 59049 = true := by decide +kernel
private theorem c973 : ok15 15679 84770 177147 = true := by decide +kernel
private theorem c974 : ok15 32063 57781 59049 = true := by decide +kernel
private theorem c975 : ok15 17215 31025 59049 = true := by decide +kernel
private theorem c976 : ok15 9023 48788 177147 = true := by decide +kernel
private theorem c977 : ok15 25407 45787 59049 = true := by decide +kernel
private theorem c978 : ok15 2879 15572 177147 = true := by decide +kernel
private theorem c979 : ok15 19263 34715 59049 = true := by decide +kernel
private theorem c980 : ok15 11071 179576 531441 = true := by decide +kernel
private theorem c981 : ok15 27455 148432 177147 = true := by decide +kernel
private theorem c982 : ok15 6975 12572 59049 = true := by decide +kernel
private theorem c983 : ok15 15167 27334 59049 = true := by decide +kernel
private theorem c984 : ok15 31551 170576 177147 = true := by decide +kernel
private theorem c985 : ok15 7999 43253 177147 = true := by decide +kernel
private theorem c986 : ok15 24383 43942 59049 = true := by decide +kernel
private theorem c987 : ok15 16191 29180 59049 = true := by decide +kernel
private theorem c988 : ok15 20671 37253 59049 = true := by decide +kernel
private theorem c989 : ok15 12479 67472 177147 = true := by decide +kernel
private theorem c990 : ok15 28863 52015 59049 = true := by decide +kernel
private theorem c991 : ok15 21695 39098 59049 = true := by decide +kernel
private theorem c992 : ok15 13503 73007 177147 = true := by decide +kernel
private theorem c993 : ok15 29887 53860 59049 = true := by decide +kernel
private theorem c994 : ok15 3263 17648 177147 = true := by decide +kernel
private theorem c995 : ok15 19647 35407 59049 = true := by decide +kernel
private theorem c996 : ok15 11455 20645 59049 = true := by decide +kernel
private theorem c997 : ok15 7359 39791 177147 = true := by decide +kernel
private theorem c998 : ok15 23743 42788 59049 = true := by decide +kernel
private theorem c999 : ok15 15551 252233 531441 = true := by decide +kernel
private theorem c1000 : ok15 31935 172651 177147 = true := by decide +kernel
private theorem c1001 : ok15 703 34262 1594323 = true := by decide +kernel
private theorem c1002 : ok15 17087 277141 531441 = true := by decide +kernel
private theorem c1003 : ok15 8895 144281 531441 = true := by decide +kernel
private theorem c1004 : ok15 25279 136667 177147 = true := by decide +kernel
private theorem c1005 : ok15 4799 8650 59049 = true := by decide +kernel
private theorem c1006 : ok15 21183 114524 177147 = true := by decide +kernel
private theorem c1007 : ok15 12991 70237 177147 = true := by decide +kernel
private theorem c1008 : ok15 29375 476432 531441 = true := by decide +kernel
private theorem c1009 : ok15 2751 14879 177147 = true := by decide +kernel
private theorem c1010 : ok15 19135 34484 59049 = true := by decide +kernel
private theorem c1011 : ok15 10943 177497 531441 = true := by decide +kernel
private theorem c1012 : ok15 27327 147739 177147 = true := by decide +kernel
private theorem c1013 : ok15 6847 12341 59049 = true := by decide +kernel
private theorem c1014 : ok15 15039 27103 59049 = true := by decide +kernel
private theorem c1015 : ok15 31423 169883 177147 = true := by decide +kernel
private theorem c1016 : ok15 5823 10496 59049 = true := by decide +kernel
private theorem c1017 : ok15 14015 25258 59049 = true := by decide +kernel
private theorem c1018 : ok15 30399 164348 177147 = true := by decide +kernel
private theorem c1019 : ok15 3775 6805 59049 = true := by decide +kernel
private theorem c1020 : ok15 20159 108989 177147 = true := by decide +kernel
private theorem c1021 : ok15 28351 51092 59049 = true := by decide +kernel
private theorem c1022 : ok15 7871 14186 59049 = true := by decide +kernel
private theorem c1023 : ok15 24255 131132 177147 = true := by decide +kernel
private theorem c1024 : ok15 16063 86845 177147 = true := by decide +kernel
private theorem c1025 : ok15 32447 526256 531441 = true := by decide +kernel
private theorem c1026 : ok15 447 2423 177147 = true := by decide +kernel
private theorem c1027 : ok15 16831 30332 59049 = true := by decide +kernel
private theorem c1028 : ok15 8639 140129 531441 = true := by decide +kernel
private theorem c1029 : ok15 25023 135283 177147 = true := by decide +kernel
private theorem c1030 : ok15 4543 8189 59049 = true := by decide +kernel
private theorem c1031 : ok15 12735 22951 59049 = true := by decide +kernel
private theorem c1032 : ok15 29119 157427 177147 = true := by decide +kernel
private theorem c1033 : ok15 2495 4498 59049 = true := by decide +kernel
private theorem c1034 : ok15 18879 102068 177147 = true := by decide +kernel
private theorem c1035 : ok15 10687 57781 177147 = true := by decide +kernel
private theorem c1036 : ok15 27071 439064 531441 = true := by decide +kernel
private theorem c1037 : ok15 6591 106913 531441 = true := by decide +kernel
private theorem c1038 : ok15 22975 124211 177147 = true := by decide +kernel
private theorem c1039 : ok15 14783 239773 531441 = true := by decide +kernel
private theorem c1040 : ok15 31167 1516481 1594323 = true := by decide +kernel
private theorem c1041 : ok15 1471 71624 1594323 = true := by decide +kernel
private theorem c1042 : ok15 17855 289595 531441 = true := by decide +kernel
private theorem c1043 : ok15 9663 1410614 4782969 = true := by decide +kernel
private theorem c1044 : ok15 26047 1267366 1594323 = true := by decide +kernel
private theorem c1045 : ok15 5567 90305 531441 = true := by decide +kernel
private theorem c1046 : ok15 21951 118675 177147 = true := by decide +kernel
private theorem c1047 : ok15 13759 223165 531441 = true := by decide +kernel
private theorem c1048 : ok15 30143 1466657 1594323 = true := by decide +kernel
private theorem c1049 : ok15 3519 19030 177147 = true := by decide +kernel
private theorem c1050 : ok15 19903 322811 531441 = true := by decide +kernel
private theorem c1051 : ok15 11711 63317 177147 = true := by decide +kernel
private theorem c1052 : ok15 28095 50630 59049 = true := by decide +kernel
private theorem c1053 : ok15 7615 123520 531441 = true := by decide +kernel
private theorem c1054 : ok15 23999 1167722 1594323 = true := by decide +kernel
private theorem c1055 : ok15 15807 85460 177147 = true := by decide +kernel
private theorem c1056 : ok15 32191 522101 531441 = true := by decide +kernel
private theorem c1057 : ok15 959 15572 531441 = true := by decide +kernel
private theorem c1058 : ok15 17343 93764 177147 = true := by decide +kernel
private theorem c1059 : ok15 9151 148432 531441 = true := by decide +kernel
private theorem c1060 : ok15 25535 1242458 1594323 = true := by decide +kernel
private theorem c1061 : ok15 5055 27334 177147 = true := by decide +kernel
private theorem c1062 : ok15 21439 347723 531441 = true := by decide +kernel
private theorem c1063 : ok15 13247 71621 177147 = true := by decide +kernel
private theorem c1064 : ok15 29631 53398 59049 = true := by decide +kernel
private theorem c1065 : ok15 3007 48788 531441 = true := by decide +kernel
private theorem c1066 : ok15 19391 104836 177147 = true := by decide +kernel
private theorem c1067 : ok15 11199 20183 59049 = true := by decide +kernel
private theorem c1068 : ok15 27583 149123 177147 = true := by decide +kernel
private theorem c1069 : ok15 7103 12802 59049 = true := by decide +kernel
private theorem c1070 : ok15 23487 126980 177147 = true := by decide +kernel
private theorem c1071 : ok15 31679 57089 59049 = true := by decide +kernel
private theorem c1072 : ok15 6079 10957 59049 = true := by decide +kernel
private theorem c1073 : ok15 22463 121445 177147 = true := by decide +kernel
private theorem c1074 : ok15 30655 55244 59049 = true := by decide +kernel
private theorem c1075 : ok15 20415 36791 59049 = true := by decide +kernel
private theorem c1076 : ok15 12223 66086 177147 = true := by decide +kernel
private theorem c1077 : ok15 28607 51553 59049 = true := by decide +kernel
private theorem c1078 : ok15 8127 43942 177147 = true := by decide +kernel
private theorem c1079 : ok15 24511 397547 531441 = true := by decide +kernel
private theorem c1080 : ok15 16319 88229 177147 = true := by decide +kernel
private theorem c1081 : ok15 32703 58934 59049 = true := by decide +kernel
private theorem c1082 : ok15 16511 29756 59049 = true := by decide +kernel
private theorem c1083 : ok15 8319 44981 177147 = true := by decide +kernel
private theorem c1084 : ok15 24703 44518 59049 = true := by decide +kernel
private theorem c1085 : ok15 2175 11765 177147 = true := by decide +kernel
private theorem c1086 : ok15 18559 33446 59049 = true := by decide +kernel
private theorem c1087 : ok15 10367 168155 531441 = true := by decide +kernel
private theorem c1088 : ok15 26751 144625 177147 = true := by decide +kernel
private theorem c1089 : ok15 6271 11303 59049 = true := by decide +kernel
private theorem c1090 : ok15 14463 26065 59049 = true := by decide +kernel
private theorem c1091 : ok15 30847 166769 177147 = true := by decide +kernel
private theorem c1092 : ok15 17535 31601 59049 = true := by decide +kernel
private theorem c1093 : ok15 9343 50516 177147 = true := by decide +kernel
private theorem c1094 : ok15 25727 46363 59049 = true := by decide +kernel
private theorem c1095 : ok15 5247 28372 177147 = true := by decide +kernel
private theorem c1096 : ok15 21631 350837 531441 = true := by decide +kernel
private theorem c1097 : ok15 13439 72659 177147 = true := by decide +kernel
private theorem c1098 : ok15 29823 53744 59049 = true := by decide +kernel
private theorem c1099 : ok15 3199 17300 177147 = true := by decide +kernel
private theorem c1100 : ok15 19583 317621 531441 = true := by decide +kernel
private theorem c1101 : ok15 11391 554282 1594323 = true := by decide +kernel
private theorem c1102 : ok15 27775 450481 531441 = true := by decide +kernel
private theorem c1103 : ok15 7295 118331 531441 = true := by decide +kernel
private theorem c1104 : ok15 23679 128017 177147 = true := by decide +kernel
private theorem c1105 : ok15 15487 27910 59049 = true := by decide +kernel
private theorem c1106 : ok15 31871 172304 177147 = true := by decide +kernel
private theorem c1107 : ok15 639 10381 531441 = true := by decide +kernel
private theorem c1108 : ok15 17023 828305 1594323 = true := by decide +kernel
private theorem c1109 : ok15 8831 47747 177147 = true := by decide +kernel
private theorem c1110 : ok15 25215 408962 531441 = true := by decide +kernel
private theorem c1111 : ok15 4735 25604 177147 = true := by decide +kernel
private theorem c1112 : ok15 21119 38059 59049 = true := by decide +kernel
private theorem c1113 : ok15 12927 209672 531441 = true := by decide +kernel
private theorem c1114 : ok15 29311 158464 177147 = true := by decide +kernel
private theorem c1115 : ok15 2687 4844 59049 = true := by decide +kernel
private theorem c1116 : ok15 19071 103106 177147 = true := by decide +kernel
private theorem c1117 : ok15 10879 58819 177147 = true := by decide +kernel
private theorem c1118 : ok15 27263 442178 531441 = true := by decide +kernel
private theorem c1119 : ok15 23167 41750 59049 = true := by decide +kernel
private theorem c1120 : ok15 14975 80963 177147 = true := by decide +kernel
private theorem c1121 : ok15 31359 56512 59049 = true := by decide +kernel
private theorem c1122 : ok15 1663 8996 177147 = true := by decide +kernel
private theorem c1123 : ok15 18047 292709 531441 = true := by decide +kernel
private theorem c1124 : ok15 9855 479546 1594323 = true := by decide +kernel
private theorem c1125 : ok15 26239 425569 531441 = true := by decide +kernel
private theorem c1126 : ok15 5759 93419 531441 = true := by decide +kernel
private theorem c1127 : ok15 22143 119713 177147 = true := by decide +kernel
private theorem c1128 : ok15 13951 25142 59049 = true := by decide +kernel
private theorem c1129 : ok15 30335 164000 177147 = true := by decide +kernel
private theorem c1130 : ok15 3711 60203 531441 = true := by decide +kernel
private theorem c1131 : ok15 20095 977771 1594323 = true := by decide +kernel
private theorem c1132 : ok15 11903 579190 1594323 = true := by decide +kernel
private theorem c1133 : ok15 28287 4129055 4782969 = true := by decide +kernel
private theorem c1134 : ok15 7807 42211 177147 = true := by decide +kernel
private theorem c1135 : ok15 24191 392354 531441 = true := by decide +kernel
private theorem c1136 : ok15 15999 778481 1594323 = true := by decide +kernel
private theorem c1137 : ok15 32383 525214 531441 = true := by decide +kernel
private theorem c1138 : ok15 6527 11765 59049 = true := by decide +kernel
private theorem c1139 : ok15 14719 26527 59049 = true := by decide +kernel
private theorem c1140 : ok15 31103 168155 177147 = true := by decide +kernel
private theorem c1141 : ok15 1407 22841 531441 = true := by decide +kernel
private theorem c1142 : ok15 17791 96187 177147 = true := by decide +kernel
private theorem c1143 : ok15 9599 17300 59049 = true := by decide +kernel
private theorem c1144 : ok15 25983 140474 177147 = true := by decide +kernel
private theorem c1145 : ok15 5503 9919 59049 = true := by decide +kernel
private theorem c1146 : ok15 21887 118331 177147 = true := by decide +kernel
private theorem c1147 : ok15 30079 54206 59049 = true := by decide +kernel
private theorem c1148 : ok15 7551 13610 59049 = true := by decide +kernel
private theorem c1149 : ok15 15743 28372 59049 = true := by decide +kernel
private theorem c1150 : ok15 32127 173690 177147 = true := by decide +kernel
private theorem c1151 : ok15 895 1615 59049 = true := by decide +kernel
private theorem c1152 : ok15 17279 93419 177147 = true := by decide +kernel
private theorem c1153 : ok15 25471 45902 59049 = true := by decide +kernel
private theorem c1154 : ok15 4991 8996 59049 = true := by decide +kernel
private theorem c1155 : ok15 21375 115562 177147 = true := by decide +kernel
private theorem c1156 : ok15 13183 71275 177147 = true := by decide +kernel
private theorem c1157 : ok15 29567 479546 531441 = true := by decide +kernel
private theorem c1158 : ok15 2943 47749 531441 = true := by decide +kernel
private theorem c1159 : ok15 19327 940409 1594323 = true := by decide +kernel
private theorem c1160 : ok15 11135 60203 177147 = true := by decide +kernel
private theorem c1161 : ok15 27519 446330 531441 = true := by decide +kernel
private theorem c1162 : ok15 7039 38060 177147 = true := by decide +kernel
private theorem c1163 : ok15 23423 42211 59049 = true := by decide +kernel
private theorem c1164 : ok15 15231 247040 531441 = true := by decide +kernel
private theorem c1165 : ok15 31615 170920 177147 = true := by decide +kernel
private theorem c1166 : ok15 1919 10381 177147 = true := by decide +kernel
private theorem c1167 : ok15 18303 296864 531441 = true := by decide +kernel
private theorem c1168 : ok15 10111 54668 177147 = true := by decide +kernel
private theorem c1169 : ok15 26495 47747 59049 = true := by decide +kernel
private theorem c1170 : ok15 6015 32525 177147 = true := by decide +kernel
private theorem c1171 : ok15 22399 40366 59049 = true := by decide +kernel
private theorem c1172 : ok15 14207 25604 59049 = true := by decide +kernel
private theorem c1173 : ok15 24447 44057 59049 = true := by decide +kernel
private theorem c1174 : ok15 16255 87884 177147 = true := by decide +kernel
private theorem c1175 : ok15 32639 58819 59049 = true := by decide +kernel
private theorem c1176 : ok15 4351 7843 59049 = true := by decide +kernel
private theorem c1177 : ok15 20735 112103 177147 = true := by decide +kernel
private theorem c1178 : ok15 28927 52130 59049 = true := by decide +kernel
private theorem c1179 : ok15 18687 33677 59049 = true := by decide +kernel
private theorem c1180 : ok15 10495 56744 177147 = true := by decide +kernel
private theorem c1181 : ok15 26879 48439 59049 = true := by decide +kernel
private theorem c1182 : ok15 6399 34600 177147 = true := by decide +kernel
private theorem c1183 : ok15 22783 369521 531441 = true := by decide +kernel
private theorem c1184 : ok15 14591 78887 177147 = true := by decide +kernel
private theorem c1185 : ok15 30975 55820 59049 = true := by decide +kernel
private theorem c1186 : ok15 1279 20762 531441 = true := by decide +kernel
private theorem c1187 : ok15 17663 95494 177147 = true := by decide +kernel
private theorem c1188 : ok15 9471 17069 59049 = true := by decide +kernel
private theorem c1189 : ok15 25855 139781 177147 = true := by decide +kernel
private theorem c1190 : ok15 5375 9688 59049 = true := by decide +kernel
private theorem c1191 : ok15 21759 117638 177147 = true := by decide +kernel
private theorem c1192 : ok15 29951 53975 59049 = true := by decide +kernel
private theorem c1193 : ok15 3327 17992 177147 = true := by decide +kernel
private theorem c1194 : ok15 19711 319697 531441 = true := by decide +kernel
private theorem c1195 : ok15 11519 62279 177147 = true := by decide +kernel
private theorem c1196 : ok15 27903 50284 59049 = true := by decide +kernel
private theorem c1197 : ok15 7423 120406 531441 = true := by decide +kernel
private theorem c1198 : ok15 23807 1158380 1594323 = true := by decide +kernel
private theorem c1199 : ok15 15615 84422 177147 = true := by decide +kernel
private theorem c1200 : ok15 31999 518987 531441 = true := by decide +kernel
private theorem c1201 : ok15 767 1384 59049 = true := by decide +kernel
private theorem c1202 : ok15 17151 92726 177147 = true := by decide +kernel
private theorem c1203 : ok15 8959 48439 177147 = true := by decide +kernel
private theorem c1204 : ok15 25343 411038 531441 = true := by decide +kernel
private theorem c1205 : ok15 4863 78887 531441 = true := by decide +kernel
private theorem c1206 : ok15 21247 114869 177147 = true := by decide +kernel
private theorem c1207 : ok15 13055 211747 531441 = true := by decide +kernel
private theorem c1208 : ok15 29439 1432403 1594323 = true := by decide +kernel
private theorem c1209 : ok15 2815 5075 59049 = true := by decide +kernel
private theorem c1210 : ok15 11007 19837 59049 = true := by decide +kernel
private theorem c1211 : ok15 27391 148085 177147 = true := by decide +kernel
private theorem c1212 : ok15 6911 112103 531441 = true := by decide +kernel
private theorem c1213 : ok15 23295 125941 177147 = true := by decide +kernel
private theorem c1214 : ok15 15103 27218 59049 = true := by decide +kernel
private theorem c1215 : ok15 31487 170228 177147 = true := by decide +kernel
private theorem c1216 : ok15 1791 9688 177147 = true := by decide +kernel
private theorem c1217 : ok15 18175 294785 531441 = true := by decide +kernel
private theorem c1218 : ok15 9983 53975 177147 = true := by decide +kernel
private theorem c1219 : ok15 26367 47516 59049 = true := by decide +kernel
private theorem c1220 : ok15 5887 95494 531441 = true := by decide +kernel
private theorem c1221 : ok15 22271 1083644 1594323 = true := by decide +kernel
private theorem c1222 : ok15 14079 76118 177147 = true := by decide +kernel
private theorem c1223 : ok15 30463 494075 531441 = true := by decide +kernel
private theorem c1224 : ok15 3839 62279 531441 = true := by decide +kernel
private theorem c1225 : ok15 20223 109333 177147 = true := by decide +kernel
private theorem c1226 : ok15 12031 195139 531441 = true := by decide +kernel
private theorem c1227 : ok15 28415 1382579 1594323 = true := by decide +kernel
private theorem c1228 : ok15 7935 1158380 4782969 = true := by decide +kernel
private theorem c1229 : ok15 24319 1183288 1594323 = true := by decide +kernel
private theorem c1230 : ok15 16127 261569 531441 = true := by decide +kernel
private theorem c1231 : ok15 32511 1581869 1594323 = true := by decide +kernel
private theorem c1232 : ok15 511 2768 177147 = true := by decide +kernel
private theorem c1233 : ok15 16895 274025 531441 = true := by decide +kernel
private theorem c1234 : ok15 8703 423494 1594323 = true := by decide +kernel
private theorem c1235 : ok15 25087 406885 531441 = true := by decide +kernel
private theorem c1236 : ok15 4607 74735 531441 = true := by decide +kernel
private theorem c1237 : ok15 20991 113485 177147 = true := by decide +kernel
private theorem c1238 : ok15 12799 23066 59049 = true := by decide +kernel
private theorem c1239 : ok15 29183 157772 177147 = true := by decide +kernel
private theorem c1240 : ok15 2559 41519 531441 = true := by decide +kernel
private theorem c1241 : ok15 18943 921719 1594323 = true := by decide +kernel
private theorem c1242 : ok15 10751 523138 1594323 = true := by decide +kernel
private theorem c1243 : ok15 27135 3960899 4782969 = true := by decide +kernel
private theorem c1244 : ok15 6655 35983 177147 = true := by decide +kernel
private theorem c1245 : ok15 23039 373670 531441 = true := by decide +kernel
private theorem c1246 : ok15 14847 722429 1594323 = true := by decide +kernel
private theorem c1247 : ok15 31231 506530 531441 = true := by decide +kernel
private theorem c1248 : ok15 1535 2768 59049 = true := by decide +kernel
private theorem c1249 : ok15 17919 96878 177147 = true := by decide +kernel
private theorem c1250 : ok15 9727 52591 177147 = true := by decide +kernel
private theorem c1251 : ok15 26111 423494 531441 = true := by decide +kernel
private theorem c1252 : ok15 22015 39674 59049 = true := by decide +kernel
private theorem c1253 : ok15 13823 74735 177147 = true := by decide +kernel
private theorem c1254 : ok15 30207 54436 59049 = true := by decide +kernel
private theorem c1255 : ok15 3583 19376 177147 = true := by decide +kernel
private theorem c1256 : ok15 19967 35983 59049 = true := by decide +kernel
private theorem c1257 : ok15 11775 190988 531441 = true := by decide +kernel
private theorem c1258 : ok15 28159 152236 177147 = true := by decide +kernel
private theorem c1259 : ok15 7679 41519 177147 = true := by decide +kernel
private theorem c1260 : ok15 24063 390278 531441 = true := by decide +kernel
private theorem c1261 : ok15 15871 772253 1594323 = true := by decide +kernel
private theorem c1262 : ok15 32255 523138 531441 = true := by decide +kernel
private theorem c1263 : ok15 1023 5536 177147 = true := by decide +kernel
private theorem c1264 : ok15 17407 282329 531441 = true := by decide +kernel
private theorem c1265 : ok15 9215 49823 177147 = true := by decide +kernel
private theorem c1266 : ok15 25599 46132 59049 = true := by decide +kernel
private theorem c1267 : ok15 5119 83038 531441 = true := by decide +kernel
private theorem c1268 : ok15 21503 1046276 1594323 = true := by decide +kernel
private theorem c1269 : ok15 13311 71966 177147 = true := by decide +kernel
private theorem c1270 : ok15 29695 481619 531441 = true := by decide +kernel
private theorem c1271 : ok15 3071 49823 531441 = true := by decide +kernel
private theorem c1272 : ok15 19455 105181 177147 = true := by decide +kernel
private theorem c1273 : ok15 11263 182683 531441 = true := by decide +kernel
private theorem c1274 : ok15 27647 1345211 1594323 = true := by decide +kernel
private theorem c1275 : ok15 7167 1046276 4782969 = true := by decide +kernel
private theorem c1276 : ok15 23551 1145920 1594323 = true := by decide +kernel
private theorem c1277 : ok15 15359 249113 531441 = true := by decide +kernel
private theorem c1278 : ok15 31743 1544501 1594323 = true := by decide +kernel
private theorem c1279 : ok15 2047 33215 531441 = true := by decide +kernel
private theorem c1280 : ok15 18431 896807 1594323 = true := by decide +kernel
private theorem c1281 : ok15 10239 498226 1594323 = true := by decide +kernel
private theorem c1282 : ok15 26623 3886163 4782969 = true := by decide +kernel
private theorem c1283 : ok15 6143 33215 177147 = true := by decide +kernel
private theorem c1284 : ok15 22527 365366 531441 = true := by decide +kernel
private theorem c1285 : ok15 14335 697517 1594323 = true := by decide +kernel
private theorem c1286 : ok15 30719 498226 531441 = true := by decide +kernel
private theorem c1287 : ok15 4095 66430 531441 = true := by decide +kernel
private theorem c1288 : ok15 20479 996452 1594323 = true := by decide +kernel
private theorem c1289 : ok15 12287 597871 1594323 = true := by decide +kernel
private theorem c1290 : ok15 28671 4185098 4782969 = true := by decide +kernel
private theorem c1291 : ok15 8191 1195742 4782969 = true := by decide +kernel
private theorem c1292 : ok15 24575 1195742 1594323 = true := by decide +kernel
private theorem c1293 : ok15 16383 2391484 4782969 = true := by decide +kernel
private theorem c1294 : ok15 32767 14348906 14348907 = true := by decide +kernel

private def g0 : List (ℕ × ℕ × ℕ) := [
  (27, 155, 177147), (16411, 29576, 59049), (8219, 133325, 531441), (24603, 133015, 177147), (4123, 7433, 59049),
  (12315, 22195, 59049), (28699, 155159, 177147), (6171, 33371, 177147), (22555, 40648, 59049), (14363, 25886, 59049),
  (1051, 5690, 177147), (17435, 282791, 531441), (9243, 449792, 1594323), (25627, 415651, 531441), (5147, 83501, 531441),
  (21531, 116407, 177147), (13339, 24040, 59049), (29723, 160694, 177147), (3099, 16762, 177147), (19483, 316007, 531441),
  (11291, 61049, 177147), (27675, 49874, 59049), (7195, 38906, 177147), (23579, 42493, 59049), (15387, 27731, 59049),
  (4635, 8356, 59049), (21019, 113642, 177147), (29211, 52643, 59049), (5659, 10201, 59049), (22043, 119177, 177147),
  (30235, 54488, 59049), (19995, 36035, 59049), (11803, 63818, 177147), (28187, 50797, 59049), (7707, 41674, 177147),
  (24091, 390743, 531441), (15899, 85961, 177147), (32283, 58178, 59049), (283, 4616, 531441), (16667, 90112, 177147),
  (8475, 15275, 59049), (24859, 134399, 177147), (4379, 7894, 59049), (20763, 112256, 177147), (28955, 52181, 59049),
  (6427, 11585, 59049), (14619, 26347, 59049), (31003, 167615, 177147), (1307, 63665, 1594323), (17691, 286942, 531441),
  (9499, 154082, 531441), (25883, 139934, 177147), (5403, 9739, 59049), (21787, 117791, 177147), (13595, 73504, 177147),
  (29979, 486233, 531441), (3355, 18146, 177147), (19739, 35573, 59049), (11547, 187298, 531441), (27931, 151006, 177147),
  (7451, 13430, 59049), (15643, 28192, 59049), (32027, 173150, 177147), (795, 4306, 177147), (17179, 278639, 531441)]
private theorem ag0 : AllOk g0 := ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, trivial⟩

private def g1 : List (ℕ × ℕ × ℕ) := [
  (8987, 48593, 177147), (25371, 45722, 59049), (4891, 26450, 177147), (21275, 38341, 59049), (13083, 23579, 59049),
  (2843, 46133, 531441), (19227, 103951, 177147), (11035, 19888, 59049), (27419, 148238, 177147), (6939, 337688, 1594323),
  (23323, 378283, 531441), (15131, 245423, 531441), (31515, 170381, 177147), (1819, 88573, 1594323), (18203, 2657204, 4782969),
  (10011, 487154, 1594323), (26395, 428105, 531441), (5915, 287864, 1594323), (22299, 361675, 531441), (14107, 228815, 531441),
  (30491, 164845, 177147), (3867, 6971, 59049), (20251, 109487, 177147), (12059, 65200, 177147), (28443, 461321, 531441),
  (7963, 129170, 531441), (24347, 131630, 177147), (16155, 262030, 531441), (32539, 1583252, 1594323), (155, 283, 59049),
  (16539, 89423, 177147), (24731, 44570, 59049), (1179, 2128, 59049), (17563, 94958, 177147), (25755, 46415, 59049),
  (3227, 17455, 177147), (19611, 318086, 531441), (11419, 61742, 177147), (27803, 50105, 59049), (7323, 39599, 177147),
  (23707, 42724, 59049), (15515, 27962, 59049), (667, 10844, 531441), (17051, 92188, 177147), (8859, 15967, 59049),
  (25243, 136475, 177147), (4763, 231821, 1594323), (21147, 342994, 531441), (12955, 210134, 531441), (29339, 158618, 177147),
  (2715, 14687, 177147), (19099, 34420, 59049), (10907, 19658, 59049), (6811, 36830, 177147), (23195, 41801, 59049),
  (15003, 243350, 531441), (31387, 169690, 177147), (1691, 9152, 177147), (18075, 32575, 59049), (9883, 17813, 59049),
  (3739, 60668, 531441), (20123, 108796, 177147), (11931, 21503, 59049), (28315, 153083, 177147), (7835, 14122, 59049)]
private theorem ag1 : AllOk g1 := ⟨c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129, trivial⟩

private def g2 : List (ℕ × ℕ × ℕ) := [
  (24219, 130940, 177147), (32411, 58409, 59049), (16795, 30269, 59049), (8603, 46520, 177147), (24987, 45031, 59049),
  (2459, 13304, 177147), (18843, 33959, 59049), (10651, 172772, 531441), (27035, 146164, 177147), (6555, 11816, 59049),
  (14747, 26578, 59049), (31131, 168308, 177147), (7579, 40985, 177147), (23963, 43186, 59049), (15771, 28424, 59049),
  (91, 167, 59049), (16475, 89075, 177147), (8283, 44788, 177147), (24667, 400085, 531441), (20571, 37073, 59049),
  (12379, 66932, 177147), (28763, 51835, 59049), (2139, 11573, 177147), (18523, 33382, 59049), (10331, 167579, 531441),
  (26715, 144433, 177147), (6235, 33716, 177147), (22619, 366869, 531441), (14427, 702026, 1594323), (30811, 499729, 531441),
  (1115, 6038, 177147), (17499, 31537, 59049), (9307, 16775, 59049), (5211, 28181, 177147), (21595, 38918, 59049),
  (13403, 217403, 531441), (29787, 161041, 177147), (19547, 35228, 59049), (11355, 61397, 177147), (27739, 49990, 59049),
  (603, 1090, 59049), (16987, 91844, 177147), (25179, 45377, 59049), (4699, 8471, 59049), (21083, 113987, 177147),
  (12891, 69700, 177147), (29275, 474821, 531441), (2651, 4781, 59049), (10843, 19543, 59049), (27227, 147203, 177147),
  (1627, 2936, 59049), (9819, 17698, 59049), (26203, 141668, 177147), (859, 1552, 59049), (17243, 93230, 177147),
  (25435, 45839, 59049), (1883, 3397, 59049), (18267, 98765, 177147), (26459, 47684, 59049), (3931, 21262, 177147),
  (20315, 329507, 531441), (12123, 65549, 177147), (28507, 51374, 59049), (8027, 43406, 177147), (24411, 43993, 59049)]
private theorem ag2 : AllOk g2 := ⟨c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159, c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191, c192, c193, c194, trivial⟩

private def g3 : List (ℕ × ℕ × ℕ) := [
  (16219, 29231, 59049), (251, 1367, 177147), (16635, 29980, 59049), (8443, 136961, 531441), (24827, 134227, 177147),
  (4347, 23510, 177147), (20731, 336251, 531441), (12539, 610172, 1594323), (28923, 469111, 531441), (18683, 33671, 59049),
  (10491, 56726, 177147), (26875, 48433, 59049), (6395, 34582, 177147), (22779, 369467, 531441), (14587, 78869, 177147),
  (30971, 55814, 59049), (17659, 31826, 59049), (9467, 51191, 177147), (25851, 46588, 59049), (3323, 17975, 177147),
  (19707, 35516, 59049), (11515, 186785, 531441), (27899, 150835, 177147), (7419, 13373, 59049), (15611, 28135, 59049),
  (31995, 172979, 177147), (763, 1379, 59049), (8955, 16141, 59049), (25339, 136997, 177147), (2811, 5069, 59049),
  (19195, 103781, 177147), (11003, 59494, 177147), (27387, 444203, 531441), (23291, 41975, 59049), (15099, 81638, 177147),
  (31483, 56737, 59049), (7931, 14296, 59049), (24315, 131462, 177147), (32507, 58583, 59049), (23547, 42437, 59049),
  (15355, 83024, 177147), (31739, 57199, 59049), (2043, 11056, 177147), (18427, 298889, 531441), (10235, 55343, 177147),
  (26619, 47972, 59049), (6139, 33200, 177147), (22523, 40591, 59049), (14331, 25829, 59049), (24571, 44282, 59049),
  (16379, 88559, 177147), (32763, 59044, 59049), (71, 395, 177147), (16455, 29656, 59049), (8263, 14894, 59049),
  (4167, 22538, 177147), (20551, 37037, 59049), (12359, 200474, 531441), (28743, 155398, 177147), (18503, 33347, 59049),
  (10311, 55754, 177147), (26695, 48109, 59049), (17479, 31502, 59049), (9287, 50219, 177147), (25671, 46264, 59049)]
private theorem ag3 : AllOk g3 := ⟨c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223, c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239, c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255, c256, c257, c258, c259, trivial⟩

private def g4 : List (ℕ × ℕ × ℕ) := [
  (327, 1777, 177147), (16711, 271052, 531441), (8519, 46064, 177147), (24903, 44879, 59049), (4423, 23921, 177147),
  (20807, 37498, 59049), (12615, 22736, 59049), (2375, 38546, 531441), (18759, 101422, 177147), (10567, 19045, 59049),
  (26951, 145709, 177147), (6471, 314927, 1594323), (22855, 370696, 531441), (14663, 237836, 531441), (31047, 167852, 177147),
  (1351, 2438, 59049), (9543, 17200, 59049), (25927, 140174, 177147), (5447, 88370, 531441), (21831, 118030, 177147),
  (13639, 24581, 59049), (30023, 162317, 177147), (3399, 18386, 177147), (19783, 35653, 59049), (11591, 20891, 59049),
  (17223, 31040, 59049), (9031, 48833, 177147), (25415, 45802, 59049), (4935, 26689, 177147), (21319, 345788, 531441),
  (13127, 70976, 177147), (29511, 53183, 59049), (2887, 5206, 59049), (19271, 104192, 177147), (27463, 49493, 59049),
  (1863, 3361, 59049), (18247, 98657, 177147), (26439, 47648, 59049), (167, 911, 177147), (16551, 268454, 531441),
  (8359, 406781, 1594323), (24743, 401314, 531441), (4263, 69164, 531441), (20647, 111628, 177147), (12455, 22447, 59049),
  (28839, 155915, 177147), (2215, 11983, 177147), (18599, 301670, 531441), (10407, 56270, 177147), (26791, 48281, 59049),
  (6311, 34127, 177147), (22695, 40900, 59049), (14503, 26138, 59049), (5287, 28592, 177147), (21671, 39055, 59049),
  (13479, 24293, 59049), (3239, 5840, 59049), (11431, 20602, 59049), (27815, 150380, 177147), (7335, 118988, 531441),
  (23719, 128236, 177147), (15527, 27983, 59049), (31911, 172523, 177147), (4775, 8608, 59049), (21159, 114398, 177147)]
private theorem ag4 : AllOk g4 := ⟨c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279, c280, c281, c282, c283, c284, c285, c286, c287, c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319, c320, c321, c322, c323, c324, trivial⟩

private def g5 : List (ℕ × ℕ × ℕ) := [
  (29351, 52895, 59049), (19111, 34442, 59049), (10919, 59039, 177147), (27303, 49204, 59049), (6823, 36895, 177147),
  (23207, 376406, 531441), (15015, 81182, 177147), (31399, 56585, 59049), (3751, 6763, 59049), (20135, 108863, 177147),
  (28327, 51050, 59049), (19367, 34904, 59049), (11175, 60425, 177147), (27559, 49666, 59049), (1959, 10601, 177147),
  (18343, 33058, 59049), (10151, 18296, 59049), (6055, 32744, 177147), (22439, 40439, 59049), (14247, 231092, 531441),
  (30631, 165604, 177147), (20391, 36749, 59049), (12199, 65960, 177147), (28583, 51511, 59049), (103, 566, 177147),
  (16487, 29713, 59049), (8295, 14951, 59049), (2151, 34910, 531441), (18535, 100210, 177147), (10343, 18641, 59049),
  (26727, 144497, 177147), (6247, 11260, 59049), (22631, 122354, 177147), (30823, 55547, 59049), (1127, 6101, 177147),
  (17511, 31558, 59049), (9319, 16796, 59049), (5223, 28244, 177147), (21607, 38939, 59049), (13415, 217592, 531441),
  (29799, 161104, 177147), (3175, 154547, 1594323), (19559, 317236, 531441), (11367, 184376, 531441), (27751, 150032, 177147),
  (7271, 13105, 59049), (23655, 127889, 177147), (15463, 83602, 177147), (31847, 516527, 531441), (23143, 41708, 59049),
  (14951, 80837, 177147), (31335, 56470, 59049), (1639, 8869, 177147), (18023, 292328, 531441), (9831, 53156, 177147),
  (26215, 47243, 59049), (5735, 31013, 177147), (22119, 39862, 59049), (13927, 25100, 59049), (24167, 43553, 59049),
  (15975, 86372, 177147), (32359, 58315, 59049), (359, 650, 59049), (8551, 15412, 59049), (24935, 134810, 177147)]
private theorem ag5 : AllOk g5 := ⟨c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351, c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379, c380, c381, c382, c383, c384, c385, c386, c387, c388, c389, trivial⟩

private def g6 : List (ℕ × ℕ × ℕ) := [
  (2407, 4340, 59049), (18791, 101594, 177147), (10599, 57307, 177147), (26983, 437642, 531441), (22887, 41246, 59049),
  (14695, 79451, 177147), (31079, 56008, 59049), (1383, 2495, 59049), (9575, 17257, 59049), (25959, 140345, 177147),
  (5479, 88883, 531441), (21863, 118201, 177147), (13671, 24638, 59049), (30055, 162488, 177147), (3431, 55667, 531441),
  (19815, 107129, 177147), (11623, 188527, 531441), (28007, 1362743, 1594323), (7527, 40699, 177147), (23911, 387818, 531441),
  (15719, 84986, 177147), (32103, 57853, 59049), (871, 42443, 1594323), (17255, 279868, 531441), (9063, 147008, 531441),
  (25447, 137576, 177147), (4967, 8953, 59049), (21351, 115433, 177147), (13159, 71146, 177147), (29543, 479159, 531441),
  (2919, 15788, 177147), (19303, 34787, 59049), (11111, 180224, 531441), (27495, 148648, 177147), (7015, 12644, 59049),
  (15207, 27406, 59049), (31591, 170792, 177147), (1895, 30755, 531441), (18279, 98825, 177147), (10087, 163615, 531441),
  (26471, 1288007, 1594323), (5991, 32395, 177147), (22375, 362906, 531441), (14183, 76682, 177147), (30567, 55085, 59049),
  (3943, 191909, 1594323), (20327, 329690, 531441), (12135, 1771469, 4782969), (28519, 1387651, 1594323), (8039, 130400, 531441),
  (24423, 132040, 177147), (16231, 263260, 531441), (32615, 1586942, 1594323), (18663, 33635, 59049), (10471, 56618, 177147),
  (26855, 48397, 59049), (1255, 6794, 177147), (17639, 31789, 59049), (9447, 17027, 59049), (5351, 28937, 177147),
  (21735, 39170, 59049), (13543, 219671, 531441), (29927, 161797, 177147), (19687, 35480, 59049), (11495, 62153, 177147)]
private theorem ag6 : AllOk g6 := ⟨c390, c391, c392, c393, c394, c395, c396, c397, c398, c399, c400, c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415, c416, c417, c418, c419, c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431, c432, c433, c434, c435, c436, c437, c438, c439, c440, c441, c442, c443, c444, c445, c446, c447, c448, c449, c450, c451, c452, c453, c454, trivial⟩

private def g7 : List (ℕ × ℕ × ℕ) := [
  (27879, 50242, 59049), (743, 4025, 177147), (17127, 30866, 59049), (8935, 144935, 531441), (25319, 136885, 177147),
  (4839, 8723, 59049), (13031, 23485, 59049), (29415, 159029, 177147), (2791, 5032, 59049), (19175, 103670, 177147),
  (10983, 59383, 177147), (27367, 443870, 531441), (6887, 111719, 531441), (23271, 125813, 177147), (15079, 244579, 531441),
  (31463, 1530899, 1594323), (1767, 3187, 59049), (18151, 98135, 177147), (26343, 47474, 59049), (5863, 10568, 59049),
  (22247, 120278, 177147), (14055, 75991, 177147), (30439, 493694, 531441), (3815, 6878, 59049), (12007, 21640, 59049),
  (28391, 153494, 177147), (487, 881, 59049), (8679, 15643, 59049), (25063, 135503, 177147), (4583, 74357, 531441),
  (20967, 113359, 177147), (12775, 23024, 59049), (29159, 157646, 177147), (2535, 13715, 177147), (18919, 34096, 59049),
  (10727, 19334, 59049), (1511, 8180, 177147), (17895, 32251, 59049), (9703, 17489, 59049), (4303, 23273, 177147),
  (20687, 37282, 59049), (12495, 22520, 59049), (2255, 4067, 59049), (10447, 18829, 59049), (26831, 145061, 177147),
  (6351, 103031, 531441), (22735, 122917, 177147), (14543, 26210, 59049), (30927, 167204, 177147), (3279, 17738, 177147),
  (19663, 35437, 59049), (11471, 20675, 59049), (4815, 8680, 59049), (21199, 114614, 177147), (29391, 52967, 59049),
  (19151, 34514, 59049), (10959, 59255, 177147), (27343, 49276, 59049), (6863, 37111, 177147), (23247, 377054, 531441),
  (15055, 81398, 177147), (31439, 56657, 59049), (1743, 28295, 531441), (18127, 98005, 177147), (9935, 17906, 59049)]
private theorem ag7 : AllOk g7 := ⟨c455, c456, c457, c458, c459, c460, c461, c462, c463, c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479, c480, c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491, c492, c493, c494, c495, c496, c497, c498, c499, c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511, c512, c513, c514, c515, c516, c517, c518, c519, trivial⟩

private def g8 : List (ℕ × ℕ × ℕ) := [
  (26319, 142292, 177147), (5839, 10525, 59049), (22223, 120149, 177147), (30415, 54812, 59049), (3791, 20503, 177147),
  (20175, 327230, 531441), (11983, 64790, 177147), (28367, 51121, 59049), (7887, 127939, 531441), (24271, 1180979, 1594323),
  (16079, 86933, 177147), (32463, 526520, 531441), (2511, 4529, 59049), (10703, 19291, 59049), (27087, 146447, 177147),
  (1487, 2683, 59049), (17871, 96623, 177147), (26063, 46970, 59049), (5583, 10064, 59049), (21967, 118766, 177147),
  (13775, 74479, 177147), (30159, 489158, 531441), (3535, 6374, 59049), (11727, 21136, 59049), (28111, 151982, 177147),
  (47, 263, 177147), (16431, 29612, 59049), (8239, 133649, 531441), (24623, 133123, 177147), (4143, 7469, 59049),
  (12335, 22231, 59049), (28719, 155267, 177147), (6191, 33479, 177147), (22575, 40684, 59049), (14383, 25922, 59049),
  (5167, 27944, 177147), (21551, 38839, 59049), (13359, 24077, 59049), (559, 1010, 59049), (16943, 91604, 177147),
  (8751, 47317, 177147), (25135, 407672, 531441), (21039, 37916, 59049), (12847, 69461, 177147), (29231, 52678, 59049),
  (6703, 12082, 59049), (23087, 124820, 177147), (31279, 56369, 59049), (1583, 25697, 531441), (17967, 97139, 177147),
  (9775, 158557, 531441), (26159, 1272833, 1594323), (5679, 30709, 177147), (22063, 357848, 531441), (13871, 74996, 177147),
  (30255, 54523, 59049), (3631, 58913, 531441), (20015, 108211, 177147), (11823, 21308, 59049), (28207, 152498, 177147),
  (7727, 13927, 59049), (24111, 130355, 177147), (32303, 58214, 59049), (4399, 7931, 59049), (12591, 22693, 59049)]
private theorem ag8 : AllOk g8 := ⟨c520, c521, c522, c523, c524, c525, c526, c527, c528, c529, c530, c531, c532, c533, c534, c535, c536, c537, c538, c539, c540, c541, c542, c543, c544, c545, c546, c547, c548, c549, c550, c551, c552, c553, c554, c555, c556, c557, c558, c559, c560, c561, c562, c563, c564, c565, c566, c567, c568, c569, c570, c571, c572, c573, c574, c575, c576, c577, c578, c579, c580, c581, c582, c583, c584, trivial⟩

private def g9 : List (ℕ × ℕ × ℕ) := [
  (28975, 156653, 177147), (5423, 9776, 59049), (13615, 24538, 59049), (29999, 162188, 177147), (3375, 6085, 59049),
  (19759, 106829, 177147), (27951, 50372, 59049), (7471, 13466, 59049), (23855, 128972, 177147), (15663, 84685, 177147),
  (32047, 519776, 531441), (111, 1822, 531441), (16495, 802628, 1594323), (8303, 44894, 177147), (24687, 400403, 531441),
  (4207, 22751, 177147), (20591, 37108, 59049), (12399, 201113, 531441), (28783, 155611, 177147), (2159, 3893, 59049),
  (18543, 100253, 177147), (10351, 55966, 177147), (26735, 433619, 531441), (22639, 40799, 59049), (14447, 78110, 177147),
  (30831, 55561, 59049), (21615, 38954, 59049), (13423, 72575, 177147), (29807, 53716, 59049), (3183, 17216, 177147),
  (19567, 35263, 59049), (11375, 20501, 59049), (7279, 39359, 177147), (23663, 42644, 59049), (15471, 250937, 531441),
  (31855, 172219, 177147), (4719, 8507, 59049), (12911, 23269, 59049), (29295, 158381, 177147), (2671, 4816, 59049),
  (19055, 103022, 177147), (27247, 49103, 59049), (6767, 12197, 59049), (23151, 125165, 177147), (14959, 80878, 177147),
  (31343, 508355, 531441), (3695, 6662, 59049), (11887, 21424, 59049), (28271, 152846, 177147), (2927, 5278, 59049),
  (19311, 104408, 177147), (27503, 49565, 59049), (18287, 32957, 59049), (10095, 54584, 177147), (26479, 47719, 59049),
  (5999, 32440, 177147), (22383, 363041, 531441), (14191, 76727, 177147), (30575, 55100, 59049), (3951, 7123, 59049),
  (20335, 109943, 177147), (28527, 51410, 59049), (239, 433, 59049), (16623, 89873, 177147), (24815, 44720, 59049)]
private theorem ag9 : AllOk g9 := ⟨c585, c586, c587, c588, c589, c590, c591, c592, c593, c594, c595, c596, c597, c598, c599, c600, c601, c602, c603, c604, c605, c606, c607, c608, c609, c610, c611, c612, c613, c614, c615, c616, c617, c618, c619, c620, c621, c622, c623, c624, c625, c626, c627, c628, c629, c630, c631, c632, c633, c634, c635, c636, c637, c638, c639, c640, c641, c642, c643, c644, c645, c646, c647, c648, c649, trivial⟩

private def g10 : List (ℕ × ℕ × ℕ) := [
  (4335, 7814, 59049), (20719, 112016, 177147), (12527, 67729, 177147), (28911, 468908, 531441), (2287, 37111, 531441),
  (18671, 908495, 1594323), (10479, 56657, 177147), (26863, 435692, 531441), (6383, 34514, 177147), (22767, 41029, 59049),
  (14575, 236402, 531441), (30959, 167374, 177147), (1263, 20503, 531441), (17647, 858671, 1594323), (9455, 51121, 177147),
  (25839, 419084, 531441), (5359, 86933, 531441), (21743, 1057961, 1594323), (13551, 659380, 1594323), (29935, 4369625, 4782969),
  (3311, 17906, 177147), (19695, 319439, 531441), (11503, 559736, 1594323), (27887, 452299, 531441), (7407, 120149, 531441),
  (23791, 128623, 177147), (15599, 28112, 59049), (31983, 172910, 177147), (751, 4067, 177147), (17135, 30880, 59049),
  (8943, 145061, 531441), (25327, 136927, 177147), (4847, 26210, 177147), (21231, 344351, 531441), (13039, 634472, 1594323),
  (29423, 477211, 531441), (19183, 34571, 59049), (10991, 59426, 177147), (27375, 49333, 59049), (6895, 37282, 177147),
  (23279, 377567, 531441), (15087, 81569, 177147), (31471, 56714, 59049), (18159, 32726, 59049), (9967, 53891, 177147),
  (26351, 47488, 59049), (3823, 20675, 177147), (20207, 36416, 59049), (12015, 194885, 531441), (28399, 153535, 177147),
  (7919, 14273, 59049), (16111, 29035, 59049), (32495, 175679, 177147), (495, 2683, 177147), (16879, 273770, 531441),
  (8687, 46970, 177147), (25071, 45181, 59049), (4591, 74479, 531441), (20975, 1020599, 1594323), (12783, 69113, 177147),
  (29167, 473060, 531441), (2543, 4585, 59049), (18927, 102329, 177147), (27119, 48872, 59049), (6639, 11966, 59049)]
private theorem ag10 : AllOk g10 := ⟨c650, c651, c652, c653, c654, c655, c656, c657, c658, c659, c660, c661, c662, c663, c664, c665, c666, c667, c668, c669, c670, c671, c672, c673, c674, c675, c676, c677, c678, c679, c680, c681, c682, c683, c684, c685, c686, c687, c688, c689, c690, c691, c692, c693, c694, c695, c696, c697, c698, c699, c700, c701, c702, c703, c704, c705, c706, c707, c708, c709, c710, c711, c712, c713, c714, trivial⟩

private def g11 : List (ℕ × ℕ × ℕ) := [
  (23023, 124472, 177147), (14831, 80185, 177147), (31215, 506276, 531441), (1519, 2740, 59049), (17903, 96794, 177147),
  (26095, 47027, 59049), (3567, 19291, 177147), (19951, 323594, 531441), (11759, 63578, 177147), (28143, 50717, 59049),
  (7663, 41435, 177147), (24047, 43336, 59049), (15855, 28574, 59049), (1007, 5453, 177147), (17391, 31342, 59049),
  (9199, 16580, 59049), (3055, 49571, 531441), (19439, 105097, 177147), (11247, 20270, 59049), (27631, 149384, 177147),
  (7151, 12889, 59049), (23535, 127241, 177147), (31727, 57176, 59049), (8175, 14735, 59049), (16367, 29497, 59049),
  (32751, 177065, 177147), (31, 175, 177147), (16415, 266246, 531441), (8223, 44462, 177147), (24607, 44345, 59049),
  (4127, 22319, 177147), (20511, 36964, 59049), (12319, 22202, 59049), (22559, 40655, 59049), (14367, 77678, 177147),
  (30751, 55417, 59049), (1055, 17131, 531441), (17439, 848555, 1594323), (9247, 49997, 177147), (25631, 415712, 531441),
  (5151, 27854, 177147), (21535, 38809, 59049), (13343, 216422, 531441), (29727, 160714, 177147), (3103, 5594, 59049),
  (19487, 105356, 177147), (11295, 61069, 177147), (27679, 448928, 531441), (23583, 42500, 59049), (15391, 83213, 177147),
  (31775, 57262, 59049), (4639, 8363, 59049), (12831, 23125, 59049), (29215, 157949, 177147), (5663, 10208, 59049),
  (13855, 24970, 59049), (30239, 163484, 177147), (3615, 6517, 59049), (19999, 108125, 177147), (28191, 50804, 59049),
  (7711, 13898, 59049), (24095, 130268, 177147), (15903, 85981, 177147), (32287, 523664, 531441), (4895, 8824, 59049)]
private theorem ag11 : AllOk g11 := ⟨c715, c716, c717, c718, c719, c720, c721, c722, c723, c724, c725, c726, c727, c728, c729, c730, c731, c732, c733, c734, c735, c736, c737, c738, c739, c740, c741, c742, c743, c744, c745, c746, c747, c748, c749, c750, c751, c752, c753, c754, c755, c756, c757, c758, c759, c760, c761, c762, c763, c764, c765, c766, c767, c768, c769, c770, c771, c772, c773, c774, c775, c776, c777, c778, c779, trivial⟩

private def g12 : List (ℕ × ℕ × ℕ) := [
  (21279, 115046, 177147), (29471, 53111, 59049), (19231, 34658, 59049), (11039, 59687, 177147), (27423, 49420, 59049),
  (6943, 37543, 177147), (23327, 378350, 531441), (15135, 81830, 177147), (31519, 56801, 59049), (3871, 6979, 59049),
  (20255, 109511, 177147), (28447, 51266, 59049), (159, 866, 177147), (16543, 29813, 59049), (8351, 135458, 531441),
  (24735, 133726, 177147), (4255, 23009, 177147), (20639, 334748, 531441), (12447, 605663, 1594323), (28831, 467608, 531441),
  (2207, 35812, 531441), (18591, 904598, 1594323), (10399, 56224, 177147), (26783, 434393, 531441), (6303, 102242, 531441),
  (22687, 1103888, 1594323), (14495, 705307, 1594323), (30879, 4507406, 4782969), (1183, 2134, 59049), (17567, 94976, 177147),
  (25759, 46421, 59049), (5279, 9515, 59049), (21663, 117119, 177147), (13471, 72832, 177147), (29855, 484217, 531441),
  (3231, 52420, 531441), (19615, 954422, 1594323), (11423, 61760, 177147), (27807, 451001, 531441), (7327, 39617, 177147),
  (23711, 42730, 59049), (15519, 251711, 531441), (31903, 172477, 177147), (671, 3635, 177147), (17055, 30736, 59049),
  (8863, 15974, 59049), (4767, 25778, 177147), (21151, 38117, 59049), (12959, 210194, 531441), (29343, 158638, 177147),
  (19103, 34427, 59049), (10911, 58994, 177147), (27295, 49189, 59049), (1695, 9170, 177147), (18079, 32581, 59049),
  (9887, 160370, 531441), (26271, 142030, 177147), (5791, 31313, 177147), (22175, 359660, 531441), (13983, 680399, 1594323),
  (30367, 492520, 531441), (20127, 36272, 59049), (11935, 64529, 177147), (28319, 51034, 59049), (7839, 42385, 177147)]
private theorem ag12 : AllOk g12 := ⟨c780, c781, c782, c783, c784, c785, c786, c787, c788, c789, c790, c791, c792, c793, c794, c795, c796, c797, c798, c799, c800, c801, c802, c803, c804, c805, c806, c807, c808, c809, c810, c811, c812, c813, c814, c815, c816, c817, c818, c819, c820, c821, c822, c823, c824, c825, c826, c827, c828, c829, c830, c831, c832, c833, c834, c835, c836, c837, c838, c839, c840, c841, c842, c843, c844, trivial⟩

private def g13 : List (ℕ × ℕ × ℕ) := [
  (24223, 392876, 531441), (16031, 86672, 177147), (32415, 58415, 59049), (16799, 30275, 59049), (8607, 46538, 177147),
  (24991, 45037, 59049), (4511, 24394, 177147), (20895, 338903, 531441), (12703, 68681, 177147), (29087, 52418, 59049),
  (2463, 4441, 59049), (18847, 101897, 177147), (27039, 48728, 59049), (1439, 7786, 177147), (17823, 289079, 531441),
  (9631, 52073, 177147), (26015, 46882, 59049), (5535, 89788, 531441), (21919, 1066526, 1594323), (13727, 74216, 177147),
  (30111, 488369, 531441), (3487, 6286, 59049), (19871, 107432, 177147), (28063, 50573, 59049), (7583, 13667, 59049),
  (23967, 129575, 177147), (15775, 85288, 177147), (32159, 521585, 531441), (927, 5021, 177147), (17311, 31198, 59049),
  (9119, 16436, 59049), (1951, 10556, 177147), (18335, 33043, 59049), (10143, 18281, 59049), (3999, 64880, 531441),
  (20383, 110200, 177147), (12191, 21971, 59049), (28575, 154487, 177147), (8095, 14590, 59049), (24479, 132344, 177147),
  (32671, 58877, 59049), (223, 3644, 531441), (16607, 89788, 177147), (8415, 15167, 59049), (24799, 134075, 177147),
  (4319, 7786, 59049), (20703, 111932, 177147), (28895, 52073, 59049), (6367, 11477, 59049), (14559, 26239, 59049),
  (30943, 167291, 177147), (5343, 9632, 59049), (13535, 24394, 59049), (29919, 161756, 177147), (479, 866, 59049),
  (8671, 15628, 59049), (25055, 135458, 177147), (4575, 74222, 531441), (20959, 113314, 177147), (12767, 23009, 59049),
  (29151, 157601, 177147), (2527, 41006, 531441), (18911, 102242, 177147), (10719, 173866, 531441), (27103, 1318760, 1594323)]
private theorem ag13 : AllOk g13 := ⟨c845, c846, c847, c848, c849, c850, c851, c852, c853, c854, c855, c856, c857, c858, c859, c860, c861, c862, c863, c864, c865, c866, c867, c868, c869, c870, c871, c872, c873, c874, c875, c876, c877, c878, c879, c880, c881, c882, c883, c884, c885, c886, c887, c888, c889, c890, c891, c892, c893, c894, c895, c896, c897, c898, c899, c900, c901, c902, c903, c904, c905, c906, c907, c908, c909, trivial⟩

private def g14 : List (ℕ × ℕ × ℕ) := [
  (6623, 35812, 177147), (23007, 373157, 531441), (14815, 80099, 177147), (31199, 56224, 59049), (1503, 2711, 59049),
  (17887, 96707, 177147), (9695, 52420, 177147), (26079, 422981, 531441), (21983, 39617, 59049), (13791, 74564, 177147),
  (30175, 54379, 59049), (7647, 13783, 59049), (24031, 129923, 177147), (32223, 58070, 59049), (991, 5366, 177147),
  (17375, 31313, 59049), (9183, 148958, 531441), (25567, 138226, 177147), (5087, 9170, 59049), (13279, 23932, 59049),
  (29663, 160370, 177147), (7135, 38582, 177147), (23519, 42385, 59049), (15327, 27623, 59049), (6111, 33047, 177147),
  (22495, 40540, 59049), (14303, 25778, 59049), (63, 350, 177147), (16447, 29641, 59049), (8255, 14879, 59049),
  (2111, 34262, 531441), (18495, 99994, 177147), (10303, 18569, 59049), (26687, 144281, 177147), (6207, 11188, 59049),
  (22591, 122138, 177147), (30783, 55475, 59049), (7231, 13034, 59049), (15423, 27796, 59049), (31807, 171962, 177147),
  (319, 577, 59049), (16703, 90305, 177147), (8511, 46018, 177147), (24895, 403775, 531441), (4415, 71624, 531441),
  (20799, 112448, 177147), (12607, 204484, 531441), (28991, 1410614, 1594323), (2367, 4268, 59049), (10559, 19030, 59049),
  (26943, 145664, 177147), (6463, 104840, 531441), (22847, 123520, 177147), (14655, 26411, 59049), (31039, 167807, 177147),
  (1343, 2423, 59049), (9535, 17185, 59049), (25919, 140129, 177147), (3391, 6113, 59049), (19775, 106913, 177147),
  (11583, 62626, 177147), (27967, 453599, 531441), (23871, 43019, 59049), (15679, 84770, 177147), (32063, 57781, 59049)]
private theorem ag14 : AllOk g14 := ⟨c910, c911, c912, c913, c914, c915, c916, c917, c918, c919, c920, c921, c922, c923, c924, c925, c926, c927, c928, c929, c930, c931, c932, c933, c934, c935, c936, c937, c938, c939, c940, c941, c942, c943, c944, c945, c946, c947, c948, c949, c950, c951, c952, c953, c954, c955, c956, c957, c958, c959, c960, c961, c962, c963, c964, c965, c966, c967, c968, c969, c970, c971, c972, c973, c974, trivial⟩

private def g15 : List (ℕ × ℕ × ℕ) := [
  (17215, 31025, 59049), (9023, 48788, 177147), (25407, 45787, 59049), (2879, 15572, 177147), (19263, 34715, 59049),
  (11071, 179576, 531441), (27455, 148432, 177147), (6975, 12572, 59049), (15167, 27334, 59049), (31551, 170576, 177147),
  (7999, 43253, 177147), (24383, 43942, 59049), (16191, 29180, 59049), (20671, 37253, 59049), (12479, 67472, 177147),
  (28863, 52015, 59049), (21695, 39098, 59049), (13503, 73007, 177147), (29887, 53860, 59049), (3263, 17648, 177147),
  (19647, 35407, 59049), (11455, 20645, 59049), (7359, 39791, 177147), (23743, 42788, 59049), (15551, 252233, 531441),
  (31935, 172651, 177147), (703, 34262, 1594323), (17087, 277141, 531441), (8895, 144281, 531441), (25279, 136667, 177147),
  (4799, 8650, 59049), (21183, 114524, 177147), (12991, 70237, 177147), (29375, 476432, 531441), (2751, 14879, 177147),
  (19135, 34484, 59049), (10943, 177497, 531441), (27327, 147739, 177147), (6847, 12341, 59049), (15039, 27103, 59049),
  (31423, 169883, 177147), (5823, 10496, 59049), (14015, 25258, 59049), (30399, 164348, 177147), (3775, 6805, 59049),
  (20159, 108989, 177147), (28351, 51092, 59049), (7871, 14186, 59049), (24255, 131132, 177147), (16063, 86845, 177147),
  (32447, 526256, 531441), (447, 2423, 177147), (16831, 30332, 59049), (8639, 140129, 531441), (25023, 135283, 177147),
  (4543, 8189, 59049), (12735, 22951, 59049), (29119, 157427, 177147), (2495, 4498, 59049), (18879, 102068, 177147),
  (10687, 57781, 177147), (27071, 439064, 531441), (6591, 106913, 531441), (22975, 124211, 177147), (14783, 239773, 531441)]
private theorem ag15 : AllOk g15 := ⟨c975, c976, c977, c978, c979, c980, c981, c982, c983, c984, c985, c986, c987, c988, c989, c990, c991, c992, c993, c994, c995, c996, c997, c998, c999, c1000, c1001, c1002, c1003, c1004, c1005, c1006, c1007, c1008, c1009, c1010, c1011, c1012, c1013, c1014, c1015, c1016, c1017, c1018, c1019, c1020, c1021, c1022, c1023, c1024, c1025, c1026, c1027, c1028, c1029, c1030, c1031, c1032, c1033, c1034, c1035, c1036, c1037, c1038, c1039, trivial⟩

private def g16 : List (ℕ × ℕ × ℕ) := [
  (31167, 1516481, 1594323), (1471, 71624, 1594323), (17855, 289595, 531441), (9663, 1410614, 4782969), (26047, 1267366, 1594323),
  (5567, 90305, 531441), (21951, 118675, 177147), (13759, 223165, 531441), (30143, 1466657, 1594323), (3519, 19030, 177147),
  (19903, 322811, 531441), (11711, 63317, 177147), (28095, 50630, 59049), (7615, 123520, 531441), (23999, 1167722, 1594323),
  (15807, 85460, 177147), (32191, 522101, 531441), (959, 15572, 531441), (17343, 93764, 177147), (9151, 148432, 531441),
  (25535, 1242458, 1594323), (5055, 27334, 177147), (21439, 347723, 531441), (13247, 71621, 177147), (29631, 53398, 59049),
  (3007, 48788, 531441), (19391, 104836, 177147), (11199, 20183, 59049), (27583, 149123, 177147), (7103, 12802, 59049),
  (23487, 126980, 177147), (31679, 57089, 59049), (6079, 10957, 59049), (22463, 121445, 177147), (30655, 55244, 59049),
  (20415, 36791, 59049), (12223, 66086, 177147), (28607, 51553, 59049), (8127, 43942, 177147), (24511, 397547, 531441),
  (16319, 88229, 177147), (32703, 58934, 59049), (16511, 29756, 59049), (8319, 44981, 177147), (24703, 44518, 59049),
  (2175, 11765, 177147), (18559, 33446, 59049), (10367, 168155, 531441), (26751, 144625, 177147), (6271, 11303, 59049),
  (14463, 26065, 59049), (30847, 166769, 177147), (17535, 31601, 59049), (9343, 50516, 177147), (25727, 46363, 59049),
  (5247, 28372, 177147), (21631, 350837, 531441), (13439, 72659, 177147), (29823, 53744, 59049), (3199, 17300, 177147),
  (19583, 317621, 531441), (11391, 554282, 1594323), (27775, 450481, 531441), (7295, 118331, 531441), (23679, 128017, 177147)]
private theorem ag16 : AllOk g16 := ⟨c1040, c1041, c1042, c1043, c1044, c1045, c1046, c1047, c1048, c1049, c1050, c1051, c1052, c1053, c1054, c1055, c1056, c1057, c1058, c1059, c1060, c1061, c1062, c1063, c1064, c1065, c1066, c1067, c1068, c1069, c1070, c1071, c1072, c1073, c1074, c1075, c1076, c1077, c1078, c1079, c1080, c1081, c1082, c1083, c1084, c1085, c1086, c1087, c1088, c1089, c1090, c1091, c1092, c1093, c1094, c1095, c1096, c1097, c1098, c1099, c1100, c1101, c1102, c1103, c1104, trivial⟩

private def g17 : List (ℕ × ℕ × ℕ) := [
  (15487, 27910, 59049), (31871, 172304, 177147), (639, 10381, 531441), (17023, 828305, 1594323), (8831, 47747, 177147),
  (25215, 408962, 531441), (4735, 25604, 177147), (21119, 38059, 59049), (12927, 209672, 531441), (29311, 158464, 177147),
  (2687, 4844, 59049), (19071, 103106, 177147), (10879, 58819, 177147), (27263, 442178, 531441), (23167, 41750, 59049),
  (14975, 80963, 177147), (31359, 56512, 59049), (1663, 8996, 177147), (18047, 292709, 531441), (9855, 479546, 1594323),
  (26239, 425569, 531441), (5759, 93419, 531441), (22143, 119713, 177147), (13951, 25142, 59049), (30335, 164000, 177147),
  (3711, 60203, 531441), (20095, 977771, 1594323), (11903, 579190, 1594323), (28287, 4129055, 4782969), (7807, 42211, 177147),
  (24191, 392354, 531441), (15999, 778481, 1594323), (32383, 525214, 531441), (6527, 11765, 59049), (14719, 26527, 59049),
  (31103, 168155, 177147), (1407, 22841, 531441), (17791, 96187, 177147), (9599, 17300, 59049), (25983, 140474, 177147),
  (5503, 9919, 59049), (21887, 118331, 177147), (30079, 54206, 59049), (7551, 13610, 59049), (15743, 28372, 59049),
  (32127, 173690, 177147), (895, 1615, 59049), (17279, 93419, 177147), (25471, 45902, 59049), (4991, 8996, 59049),
  (21375, 115562, 177147), (13183, 71275, 177147), (29567, 479546, 531441), (2943, 47749, 531441), (19327, 940409, 1594323),
  (11135, 60203, 177147), (27519, 446330, 531441), (7039, 38060, 177147), (23423, 42211, 59049), (15231, 247040, 531441),
  (31615, 170920, 177147), (1919, 10381, 177147), (18303, 296864, 531441), (10111, 54668, 177147), (26495, 47747, 59049)]
private theorem ag17 : AllOk g17 := ⟨c1105, c1106, c1107, c1108, c1109, c1110, c1111, c1112, c1113, c1114, c1115, c1116, c1117, c1118, c1119, c1120, c1121, c1122, c1123, c1124, c1125, c1126, c1127, c1128, c1129, c1130, c1131, c1132, c1133, c1134, c1135, c1136, c1137, c1138, c1139, c1140, c1141, c1142, c1143, c1144, c1145, c1146, c1147, c1148, c1149, c1150, c1151, c1152, c1153, c1154, c1155, c1156, c1157, c1158, c1159, c1160, c1161, c1162, c1163, c1164, c1165, c1166, c1167, c1168, c1169, trivial⟩

private def g18 : List (ℕ × ℕ × ℕ) := [
  (6015, 32525, 177147), (22399, 40366, 59049), (14207, 25604, 59049), (24447, 44057, 59049), (16255, 87884, 177147),
  (32639, 58819, 59049), (4351, 7843, 59049), (20735, 112103, 177147), (28927, 52130, 59049), (18687, 33677, 59049),
  (10495, 56744, 177147), (26879, 48439, 59049), (6399, 34600, 177147), (22783, 369521, 531441), (14591, 78887, 177147),
  (30975, 55820, 59049), (1279, 20762, 531441), (17663, 95494, 177147), (9471, 17069, 59049), (25855, 139781, 177147),
  (5375, 9688, 59049), (21759, 117638, 177147), (29951, 53975, 59049), (3327, 17992, 177147), (19711, 319697, 531441),
  (11519, 62279, 177147), (27903, 50284, 59049), (7423, 120406, 531441), (23807, 1158380, 1594323), (15615, 84422, 177147),
  (31999, 518987, 531441), (767, 1384, 59049), (17151, 92726, 177147), (8959, 48439, 177147), (25343, 411038, 531441),
  (4863, 78887, 531441), (21247, 114869, 177147), (13055, 211747, 531441), (29439, 1432403, 1594323), (2815, 5075, 59049),
  (11007, 19837, 59049), (27391, 148085, 177147), (6911, 112103, 531441), (23295, 125941, 177147), (15103, 27218, 59049),
  (31487, 170228, 177147), (1791, 9688, 177147), (18175, 294785, 531441), (9983, 53975, 177147), (26367, 47516, 59049),
  (5887, 95494, 531441), (22271, 1083644, 1594323), (14079, 76118, 177147), (30463, 494075, 531441), (3839, 62279, 531441),
  (20223, 109333, 177147), (12031, 195139, 531441), (28415, 1382579, 1594323), (7935, 1158380, 4782969), (24319, 1183288, 1594323),
  (16127, 261569, 531441), (32511, 1581869, 1594323), (511, 2768, 177147), (16895, 274025, 531441), (8703, 423494, 1594323)]
private theorem ag18 : AllOk g18 := ⟨c1170, c1171, c1172, c1173, c1174, c1175, c1176, c1177, c1178, c1179, c1180, c1181, c1182, c1183, c1184, c1185, c1186, c1187, c1188, c1189, c1190, c1191, c1192, c1193, c1194, c1195, c1196, c1197, c1198, c1199, c1200, c1201, c1202, c1203, c1204, c1205, c1206, c1207, c1208, c1209, c1210, c1211, c1212, c1213, c1214, c1215, c1216, c1217, c1218, c1219, c1220, c1221, c1222, c1223, c1224, c1225, c1226, c1227, c1228, c1229, c1230, c1231, c1232, c1233, c1234, trivial⟩

private def g19 : List (ℕ × ℕ × ℕ) := [
  (25087, 406885, 531441), (4607, 74735, 531441), (20991, 113485, 177147), (12799, 23066, 59049), (29183, 157772, 177147),
  (2559, 41519, 531441), (18943, 921719, 1594323), (10751, 523138, 1594323), (27135, 3960899, 4782969), (6655, 35983, 177147),
  (23039, 373670, 531441), (14847, 722429, 1594323), (31231, 506530, 531441), (1535, 2768, 59049), (17919, 96878, 177147),
  (9727, 52591, 177147), (26111, 423494, 531441), (22015, 39674, 59049), (13823, 74735, 177147), (30207, 54436, 59049),
  (3583, 19376, 177147), (19967, 35983, 59049), (11775, 190988, 531441), (28159, 152236, 177147), (7679, 41519, 177147),
  (24063, 390278, 531441), (15871, 772253, 1594323), (32255, 523138, 531441), (1023, 5536, 177147), (17407, 282329, 531441),
  (9215, 49823, 177147), (25599, 46132, 59049), (5119, 83038, 531441), (21503, 1046276, 1594323), (13311, 71966, 177147),
  (29695, 481619, 531441), (3071, 49823, 531441), (19455, 105181, 177147), (11263, 182683, 531441), (27647, 1345211, 1594323),
  (7167, 1046276, 4782969), (23551, 1145920, 1594323), (15359, 249113, 531441), (31743, 1544501, 1594323), (2047, 33215, 531441),
  (18431, 896807, 1594323), (10239, 498226, 1594323), (26623, 3886163, 4782969), (6143, 33215, 177147), (22527, 365366, 531441),
  (14335, 697517, 1594323), (30719, 498226, 531441), (4095, 66430, 531441), (20479, 996452, 1594323), (12287, 597871, 1594323),
  (28671, 4185098, 4782969), (8191, 1195742, 4782969), (24575, 1195742, 1594323), (16383, 2391484, 4782969), (32767, 14348906, 14348907)]
private theorem ag19 : AllOk g19 := ⟨c1235, c1236, c1237, c1238, c1239, c1240, c1241, c1242, c1243, c1244, c1245, c1246, c1247, c1248, c1249, c1250, c1251, c1252, c1253, c1254, c1255, c1256, c1257, c1258, c1259, c1260, c1261, c1262, c1263, c1264, c1265, c1266, c1267, c1268, c1269, c1270, c1271, c1272, c1273, c1274, c1275, c1276, c1277, c1278, c1279, c1280, c1281, c1282, c1283, c1284, c1285, c1286, c1287, c1288, c1289, c1290, c1291, c1292, c1293, c1294, trivial⟩

private def nodes15 : List (ℕ × ℕ × ℕ) := ((((g0 ++ g1) ++ (g2 ++ (g3 ++ g4))) ++ ((g5 ++ g6) ++ (g7 ++ (g8 ++ g9)))) ++ (((g10 ++ g11) ++ (g12 ++ (g13 ++ g14))) ++ ((g15 ++ g16) ++ (g17 ++ (g18 ++ g19)))))
private theorem all_nodes15 : AllOk nodes15 := (AllOk_append (AllOk_append (AllOk_append (AllOk_append ag0 ag1) (AllOk_append ag2 (AllOk_append ag3 ag4))) (AllOk_append (AllOk_append ag5 ag6) (AllOk_append ag7 (AllOk_append ag8 ag9)))) (AllOk_append (AllOk_append (AllOk_append ag10 ag11) (AllOk_append ag12 (AllOk_append ag13 ag14))) (AllOk_append (AllOk_append ag15 ag16) (AllOk_append ag17 (AllOk_append ag18 ag19)))))

private theorem top15_ok : consumeTop15 15 0 0 1 1 nodes15 = some [] := by decide +kernel

theorem drops_1500000000_400 : DropsWithin 1500000000 400 :=
  drops_of_verified_nodes nodes15 all_nodes15 top15_ok

end Collatz.P.S0022Aux

theorem Collatz.P.S0022 : Collatz.S.S0022 :=
  Collatz.P.S0046 Collatz.P.S0041 Collatz.P.S0022Aux.drops_1500000000_400
