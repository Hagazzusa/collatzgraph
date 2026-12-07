import Collatz.S.S0090
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Mathlib.Basic.Real.Basic

namespace Collatz.P.S0090Aux

noncomputable def scaled (n i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * (T^[i] n : ℕ) / 3 ^ oddCount T n i

private theorem self_le_scaled (n j : ℕ) : (n : ℝ) ≤ scaled n j := by
  unfold scaled
  apply (le_div_iff₀ (by positivity)).mpr
  have hn : n * 3 ^ oddCount T n j ≤ 2 ^ j * T^[j] n := by
    rw [Loop.T003_affine, Nat.mul_comm n]
    omega
  exact_mod_cast hn

private theorem scaled_add (n i j : ℕ) :
    scaled n (i + j) =
      (((2 : ℝ) ^ i) / 3 ^ oddCount T n i) * scaled (T^[i] n) j := by
  have hit : T^[i + j] n = T^[j] (T^[i] n) := by
    rw [Nat.add_comm i j, Function.iterate_add_apply]
  simp only [scaled, hit, Loop.oddCount_add, pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem scaled_mono (n : ℕ) : Monotone (scaled n) := by
  intro i l hil
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hil
  rw [scaled_add]
  have heq : scaled n i = ((2 : ℝ) ^ i / 3 ^ oddCount T n i) * (T^[i] n : ℕ) := by
    unfold scaled
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (self_le_scaled (T^[i] n) j) (by positivity)

private theorem scaled_positive {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < scaled n i := by
  exact (show (0 : ℝ) < n by exact_mod_cast hn).trans_le (self_le_scaled n i)

private theorem iter_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < T^[i] n := by
  have hstep (x : ℕ) (hx : 0 < x) : 0 < T x := by
    unfold T
    split <;> omega
  intro i
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hstep _ ih

/-- A window whose endpoint is at least its starting point has pure
reciprocal coefficient bounded by the ratio of its normalized endpoints. -/
private theorem slack_of_scaled {n i j r : ℕ} (hn : 0 < n)
    (hreturn : T^[i] n ≤ T^[j] (T^[i] n))
    (hslack : (r : ℝ) * scaled n (i + j) ≤ (r + 1 : ℝ) * scaled n i) :
    r * 2 ^ j ≤ (r + 1) * 3 ^ oddCount T (T^[i] n) j := by
  let x := T^[i] n
  let A : ℝ := (2 : ℝ) ^ i / 3 ^ oddCount T n i
  have hA : 0 < A := by dsimp [A]; positivity
  have hx : (0 : ℝ) < x := by
    dsimp only [x]
    exact_mod_cast iter_pos hn i
  have hstart : scaled n i = A * (x : ℝ) := by
    dsimp only [A, x, scaled]
    ring
  rw [scaled_add, hstart] at hslack
  have hwindow : (r : ℝ) * scaled x j ≤ (r + 1 : ℝ) * (x : ℝ) := by
    apply (mul_le_mul_iff_right₀ hA).mp
    calc
      A * ((r : ℝ) * scaled x j) = (r : ℝ) * (A * scaled x j) := by ring
      _ ≤ (r + 1 : ℝ) * (A * (x : ℝ)) := hslack
      _ = A * ((r + 1 : ℝ) * (x : ℝ)) := by ring
  have hq : 0 < (3 : ℝ) ^ oddCount T x j := by positivity
  have hwindow' := mul_le_mul_of_nonneg_right hwindow hq.le
  unfold scaled at hwindow'
  have heq : (r : ℝ) * ((2 : ℝ) ^ j * (T^[j] x : ℕ) / 3 ^ oddCount T x j) *
      3 ^ oddCount T x j = (r : ℝ) * (2 : ℝ) ^ j * (T^[j] x : ℕ) := by
    field_simp [hq.ne']
  rw [heq] at hwindow'
  have hreturn' : (x : ℝ) ≤ (T^[j] x : ℕ) := by exact_mod_cast hreturn
  have hmul := (mul_le_mul_of_nonneg_left hreturn'
    (show 0 ≤ (r : ℝ) * (2 : ℝ) ^ j by positivity)).trans hwindow'
  have hmul' : ((r : ℝ) * (2 : ℝ) ^ j) * (x : ℝ) ≤
      ((r + 1 : ℝ) * (3 : ℝ) ^ oddCount T x j) * (x : ℝ) := by
    convert hmul using 1
    ring
  have hfin := (mul_le_mul_iff_left₀ hx).mp hmul'
  exact_mod_cast hfin

end Collatz.P.S0090Aux

open Collatz.P.S0090Aux in
theorem Collatz.P.S0090 : Collatz.S.S0090 := by
  intro h88 n hn hU r hr
  obtain ⟨C, hC⟩ := (h88 n hn).mp hU
  have hcap (i : ℕ) : scaled n i ≤ (C : ℝ) := by
    unfold scaled
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hC i
  let E : Set ℝ := Set.range (scaled n)
  let M := sSup E
  have hne : E.Nonempty := ⟨scaled n 0, Set.mem_range_self 0⟩
  have hbound : BddAbove E := ⟨C, by rintro _ ⟨i, rfl⟩; exact hcap i⟩
  have hmax (i : ℕ) : scaled n i ≤ M :=
    le_csSup hbound (Set.mem_range_self i)
  have hM : 0 < M := (scaled_positive hn 0).trans_le (hmax 0)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let level : ℝ := (r : ℝ) * M / (r + 1)
  have hlevel : level < M := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hM]
  have hex : ∃ i0, level < scaled n i0 := by
    by_contra! hall
    have hm : M ≤ level := csSup_le hne (by rintro _ ⟨i, rfl⟩; exact hall i)
    exact hlevel.not_ge hm
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨i0, fun i j hi hreturn => slack_of_scaled hn hreturn ?_⟩
  have htail := hi0.trans_le (scaled_mono n hi)
  have htail' : (r : ℝ) * M < scaled n i * (r + 1 : ℝ) :=
    (div_lt_iff₀ (by positivity)).mp htail
  calc
    (r : ℝ) * scaled n (i + j) ≤ (r : ℝ) * M :=
      mul_le_mul_of_nonneg_left (hmax _) hr'.le
    _ ≤ (r + 1 : ℝ) * scaled n i := htail'.le.trans_eq (mul_comm _ _)
