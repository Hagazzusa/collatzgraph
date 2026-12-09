import Collatz.S.S0113
import Collatz.P.S0007
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Data.Rat.Lemmas

open Collatz

namespace Collatz.P.S0113Aux

private theorem oddCount_le_length (n : ℕ) (k : ℕ) : oddCount T n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    have h := Nat.mod_lt (T^[k] n) (by decide : 0 < 2)
    omega

private theorem small_error {n k : ℕ} (hn : 2 ≤ n)
    (hc : 3 ^ oddCount T n k < 2 ^ k) (h : ∀ j, j ≤ k → n ≤ T^[j] n) :
    let q : ℚ := (k : ℚ) / (oddCount T n k : ℚ)
    |Real.log 3 / Real.log 2 - (q : ℝ)| < 1 / (2 * n) := by
  let a := oddCount T n k
  change 3 ^ a < 2 ^ k at hc
  have hpow : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a :=
    Collatz.P.S0007 n k (by omega) h
  have ha : 0 < a := by
    by_contra! ha
    have ha0 : a = 0 := by omega
    simp only [ha0, pow_zero, mul_one] at hc hpow
    exact (not_lt_of_ge hpow) hc
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have logarithm_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : (2 : ℝ) ^ k ≤ (3 + 1 / (n : ℝ)) ^ a := by
    have hpowR : (2 : ℝ) ^ k * (n : ℝ) ^ a ≤ (3 * n + 1) ^ a := by
      exact_mod_cast hpow
    apply le_of_mul_le_mul_right _ (pow_pos hnR a)
    rw [← mul_pow, show (3 + 1 / (n : ℝ)) * n = 3 * n + 1 by field_simp [hnR.ne']]
    exact hpowR
  have hlogs := Real.strictMonoOn_log.monotoneOn
    (show (2 : ℝ) ^ k ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (3 + 1 / (n : ℝ)) ^ a ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hscale
  have hcrossR : (3 : ℝ) ^ a < 2 ^ k := by exact_mod_cast hc
  have hstrict := Real.strictMonoOn_log
    (show (3 : ℝ) ^ a ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
    (show (2 : ℝ) ^ k ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hcrossR
  rw [Real.log_pow, Real.log_pow] at hlogs hstrict
  have hfactor : (3 + 1 / (n : ℝ)) = 3 * (1 + 1 / (3 * n)) := by
    field_simp
  rw [hfactor, Real.log_mul (by norm_num) (by positivity)] at hlogs
  have hupper : Real.log (1 + 1 / (3 * (n : ℝ))) ≤ 1 / (3 * n) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (n : ℝ)) by positivity)
    linarith
  have horient : Real.log 3 / Real.log 2 ≤ (k : ℝ) / (a : ℝ) := by
    apply (div_le_div_iff₀ logarithm_positive haR).2
    simpa [mul_comm] using hstrict.le
  simp only [Rat.cast_div, Rat.cast_natCast]
  rw [abs_of_nonpos (sub_nonpos.mpr horient)]
  have hdiff : (k : ℝ) / a - Real.log 3 / Real.log 2 ≤
      Real.log (1 + 1 / (3 * n)) / Real.log 2 := by
    rw [sub_le_iff_le_add, ← add_div]
    apply (div_le_div_iff₀ haR logarithm_positive).2
    simpa [mul_comm, add_comm] using hlogs
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  calc
    -(Real.log 3 / Real.log 2 - (k : ℝ) / a)
        = (k : ℝ) / a - Real.log 3 / Real.log 2 := by ring
    _ ≤ Real.log (1 + 1 / (3 * n)) / Real.log 2 := hdiff
    _ ≤ (1 / (3 * n)) / Real.log 2 := div_le_div_of_nonneg_right hupper logarithm_positive.le
    _ < 1 / (2 * n) := by
      rw [div_div]
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [mul_pos hnR (sub_pos.mpr hlog2)]


open GenContFract
private theorem next_convergent_error {v : ℝ} {i : ℕ}
    (h : v ≠ v.convergent i) :
    v.convergent i ≠ v.convergent (i + 1) ∧
      |v - (v.convergent (i + 1) : ℝ)| ≤ |v - (v.convergent i : ℝ)| := by
  let g := GenContFract.of v
  have hn : ¬g.TerminatedAt i := by
    intro ht
    have hc := of_correctness_of_terminatedAt ht
    exact h (hc.trans (Real.convs_eq_convergent v i))
  have den_eq (j : ℕ) : g.dens j = (g.contsAux (j + 1)).b := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  have Bpos (j : ℕ) : 0 < g.dens j := by
    have hm : Monotone g.dens := monotone_nat_of_le_succ fun _ => of_den_mono
    have h0 : g.dens 0 = 1 := by norm_num [den_eq, g, contsAux]
    linarith [hm (Nat.zero_le j)]
  have det := (SimpContFract.of v).determinant hn
  change g.nums i * g.dens (i + 1) - g.dens i * g.nums (i + 1) = _ at det
  constructor
  · intro he
    have hc : g.convs i = g.convs (i + 1) := by
      rw [show g.convs i = (v.convergent i : ℝ) from Real.convs_eq_convergent v i,
        show g.convs (i + 1) = (v.convergent (i + 1) : ℝ) from
          Real.convs_eq_convergent v (i + 1), he]
    rw [conv_eq_num_div_den, conv_eq_num_div_den] at hc
    have hz := (div_eq_div_iff (Bpos i).ne' (Bpos (i + 1)).ne').mp hc
    have : (-1 : ℝ) ^ (i + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_comm (g.dens i), ← hz, sub_self] at det
    exact this det.symm
  by_cases hnext : g.TerminatedAt (i + 1)
  · have hz := of_correctness_of_terminatedAt hnext
    rw [Real.convs_eq_convergent] at hz
    rw [sub_eq_zero.mpr hz, abs_zero]
    exact abs_nonneg _
  have recurrence {j : ℕ} {p : Pair ℝ} (hp : g.s.get? j = some p) :
      g.dens (j + 1) = (g.contsAux j).b + p.b * g.dens j := by
    simp only [den_eq]
    rw [contsAux_recurrence hp rfl rfl]
    simp [of_partNum_eq_one (partNum_eq_s_a hp), add_comm]
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 hnext
  obtain ⟨u', hu', hu'b⟩ :=
    IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hp
  obtain ⟨u, hu, huz, huf⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hu'
  have ufpos : 0 < u.fr :=
    (IntFractPair.nth_stream_fr_nonneg hu).lt_of_ne' huz
  have hinv : u.fr⁻¹ < p.b + 1 := by
    rw [← hu'b, ← huf]
    exact Int.lt_floor_add_one _
  have hp'one : 1 ≤ p'.b := of_one_le_get?_partDen (partDen_eq_s_b hp')
  have hrec : g.dens i + g.dens (i + 1) ≤ g.dens (i + 2) := by
    rw [show i + 2 = (i + 1) + 1 by omega, recurrence hp', ← den_eq]
    nlinarith [Bpos (i + 1), mul_nonneg (sub_nonneg.mpr hp'one) (Bpos (i + 1)).le]
  have he := sub_convs_eq hu
  change v - g.convs i = if u.fr = 0 then 0 else
    (-1) ^ i / (g.dens i * (u.fr⁻¹ * g.dens i + (g.contsAux i).b)) at he
  rw [ite_eq_right huz] at he
  have hden : 0 < g.dens i * (u.fr⁻¹ * g.dens i + (g.contsAux i).b) :=
    mul_pos (Bpos i) (add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr ufpos) (Bpos i))
      zero_le_of_contsAux_b)
  -- The complete quotient is less than the next partial denominator plus one.
  have hlower : 1 / (g.dens i * (g.dens i + g.dens (i + 1))) ≤ |v - g.convs i| := by
    rw [he, abs_div, abs_neg_one_pow, abs_of_pos hden]
    apply one_div_le_one_div_of_le hden
    apply mul_le_mul_of_nonneg_left _ (Bpos i).le
    rw [recurrence hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hinv.le) (Bpos i).le]
  rw [← Real.convs_eq_convergent, ← Real.convs_eq_convergent]
  refine (abs_sub_convs_le hnext).trans (le_trans ?_ hlower)
  apply one_div_le_one_div_of_le (mul_pos (Bpos i) (add_pos (Bpos i) (Bpos (i + 1))))
  have hmono : g.dens i ≤ g.dens (i + 1) := of_den_mono
  exact mul_le_mul hmono hrec (add_pos (Bpos i) (Bpos (i + 1))).le (Bpos (i + 1)).le

private theorem rational_separation {p q : ℚ} (hpq : p ≠ q) :
    1 / ((p.den : ℝ) * q.den) ≤ |(p : ℝ) - (q : ℝ)| := by
  let r := p - q
  have hr : r ≠ 0 := sub_ne_zero.mpr hpq
  have hnr : r.num ≠ 0 := by
    intro h
    apply hr
    rw [← Rat.num_div_den r, h]
    simp
  have hnle : (1 : ℝ) ≤ |(r.num : ℝ)| := by
    have hz : (0 : ℤ) < |r.num| := abs_pos.mpr hnr
    exact_mod_cast (show (1 : ℤ) ≤ |r.num| by omega)
  have hden := Nat.le_of_dvd (Nat.mul_pos p.pos q.pos) (Rat.sub_den_dvd p q)
  have hdenR : (r.den : ℝ) ≤ (p.den : ℝ) * q.den := by exact_mod_cast hden
  calc
    1 / ((p.den : ℝ) * q.den) ≤ 1 / (r.den : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast r.pos) hdenR
    _ ≤ |(r.num : ℝ)| / (r.den : ℝ) :=
      div_le_div_of_nonneg_right hnle (by positivity)
    _ = |(p : ℝ) - (q : ℝ)| := by
      rw [← Rat.cast_sub]
      change _ = |(r : ℝ)|
      conv_rhs => rw [← Rat.num_div_den r]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
        abs_of_nonneg (show (0 : ℝ) ≤ (r.den : ℝ) by positivity)]

end Collatz.P.S0113Aux

open Collatz.P.S0113Aux in
theorem Collatz.P.S0113 : Collatz.S.S0113 := by
  intro n k hn hnk hc hs
  let a := oddCount T n k
  let q : ℚ := (k : ℚ) / (a : ℚ)
  let v := Real.log 3 / Real.log 2
  have hk : 0 < k := by
    by_contra! hk
    have : k = 0 := by omega
    subst k
    simp [oddCount] at hc
  have ha : 0 < a := by
    by_contra! ha
    have hpow := Collatz.P.S0007 n k (by omega) hs
    change 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a at hpow
    have ha0 : a = 0 := by omega
    simp [ha0] at hpow
    have : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
    omega
  have hdvd : (q.den : ℤ) ∣ (a : ℤ) := by
    simpa [q, Rat.divInt_eq_div] using Rat.den_dvd (k : ℤ) (a : ℤ)
  have hda : q.den ≤ a := Nat.le_of_dvd ha (by exact_mod_cast hdvd)
  have hdk : q.den ≤ k := hda.trans (oddCount_le_length n k)
  have herr : |v - (q : ℝ)| < 1 / (2 * (n : ℝ)) := small_error hn hc hs
  have hnkR : (2 : ℝ) * (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hnk
  have hdkR : (q.den : ℝ) ≤ k := by exact_mod_cast hdk
  have hdenR : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hbound : (2 : ℝ) * (q.den : ℝ) ^ 2 ≤ 2 * n := by
    have hsq : (q.den : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
    nlinarith
  have hleg := herr.trans_le (one_div_le_one_div_of_le (by positivity) hbound)
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent hleg
  refine ⟨i, hi, ?_⟩
  have hneq : v ≠ (v.convergent i : ℝ) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hpowR : (3 : ℝ) ^ a < 2 ^ k := by exact_mod_cast hc
    have hstrict := Real.strictMonoOn_log
      (show (3 : ℝ) ^ a ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity))
      (show (2 : ℝ) ^ k ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by positivity)) hpowR
    rw [Real.log_pow, Real.log_pow] at hstrict
    rw [← hi]
    change v ≠ ((k : ℚ) / (a : ℚ) : ℚ)
    push_cast
    exact ((div_lt_div_iff₀ hlog haR).mpr (by simpa [mul_comm] using hstrict)).ne
  obtain ⟨hdistinct, hnext⟩ := next_convergent_error hneq
  have hsep := rational_separation hdistinct
  have htriangle := abs_sub_le (v.convergent i : ℝ) v (v.convergent (i + 1) : ℝ)
  rw [abs_sub_comm (v.convergent i : ℝ) v, ← hi] at htriangle
  rw [← hi] at hsep
  rw [← hi] at hnext
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdenprod : (0 : ℝ) < (q.den : ℝ) * (v.convergent (i + 1)).den := by
    exact mul_pos hdenR (by exact_mod_cast (v.convergent (i + 1)).pos)
  -- Rational separation and the decreasing errors bound the next denominator.
  have hinv : 1 / ((q.den : ℝ) * (v.convergent (i + 1)).den) < 1 / (n : ℝ) := by
    have hh : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by ring
    linarith
  have hprod := (one_div_lt_one_div hdenprod hnR).mp hinv
  rw [← hi]
  exact_mod_cast hprod.le

