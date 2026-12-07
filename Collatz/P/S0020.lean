import Collatz.S.S0020
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-
S0020 excludes nontrivial cycles with at most 91 local minima, given the
verification bound stated by Collatz Graph.

Adapted from https://github.com/hamsade-google/collatz-mcycles-lean, commit
7938ce2ba880e376d163e0a984bb865c38af2d3a, by Hamed Sadeghi,
Moritz Firsching, and Goran Žužić. This port uses the exact cutoff
704 * 2^60, a six-stage certificate, and a bridge to the Collatz Graph
definitions. It assembles the proof in one file for Lean 4.36.

Take a least period and split it into odd and even runs between local minima.
A Raney rotation supplies suffix odd-count bounds, which telescope to lower
bounds on the minima. Six certified steps force K >= Ktop for the odd count K.
At that threshold the Pade bound contradicts the cycle-product linear form.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

namespace Collatz.P.S0020Aux

-- Upstream shortcut and cycle definitions (CollatzMCycles/SpecDefs.lean).
section
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1
def collatzShortcut (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2
def IsMCycle (m n : ℕ) : Prop :=
  0 < n ∧ ∃ p > 0, collatzShortcut^[p] n = n ∧
    ((List.range p).map (collatzShortcut^[·] n)).Nodup ∧
    ((Finset.range p).filter fun i =>
      collatzShortcut^[i + 1] n < collatzShortcut^[i] n ∧
      collatzShortcut^[i + 1] n < collatzShortcut^[i + 2] n).card = m
end

-- Cycle traversal and exclusion of small values (CollatzMCycles/Orbit.lean).
section
namespace CollatzMCycles
theorem collatzShortcut_of_even {n : ℕ} (h : Even n) : collatzShortcut n = n / 2 := by
  simp [collatzShortcut, h]
theorem collatzShortcut_of_odd {n : ℕ} (h : Odd n) : collatzShortcut n = (3 * n + 1) / 2 := by
  simp [collatzShortcut, Nat.not_even_iff_odd.mpr h]
theorem two_mul_collatzShortcut_add_one_of_odd {n : ℕ} (h : Odd n) :
    2 * (collatzShortcut n + 1) = 3 * (n + 1) := by
  rw [collatzShortcut_of_odd h]
  obtain ⟨r, rfl⟩ := h
  omega
theorem collatzShortcut_pos {n : ℕ} (hn : 0 < n) : 0 < collatzShortcut n := by
  unfold collatzShortcut
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    omega
  · omega
theorem iterate_collatzShortcut_pos {n : ℕ} (hn : 0 < n) (i : ℕ) :
    0 < collatzShortcut^[i] n := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact collatzShortcut_pos ih
theorem collatzShortcut_lt_of_even {n : ℕ} (hn : 0 < n) (h : Even n) :
    collatzShortcut n < n := by
  rw [collatzShortcut_of_even h]
  omega
theorem lt_collatzShortcut_of_odd {n : ℕ} (h : Odd n) : n < collatzShortcut n := by
  have := two_mul_collatzShortcut_add_one_of_odd h
  omega
theorem localMin_iff {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (collatzShortcut^[i + 1] n < collatzShortcut^[i] n ∧
      collatzShortcut^[i + 1] n < collatzShortcut^[i + 2] n) ↔
    (Even (collatzShortcut^[i] n) ∧ Odd (collatzShortcut^[i + 1] n)) := by
  have h1 : collatzShortcut^[i + 1] n = collatzShortcut (collatzShortcut^[i] n) :=
    Function.iterate_succ_apply' _ _ _
  have h2 : collatzShortcut^[i + 2] n = collatzShortcut (collatzShortcut^[i + 1] n) :=
    Function.iterate_succ_apply' _ _ _
  have p0 := iterate_collatzShortcut_pos hn i
  have p1 := iterate_collatzShortcut_pos hn (i + 1)
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra he
      rw [Nat.not_even_iff_odd] at he
      have := lt_collatzShortcut_of_odd he
      rw [← h1] at this
      omega
    · by_contra ho
      rw [Nat.not_odd_iff_even] at ho
      have := collatzShortcut_lt_of_even p1 ho
      rw [← h2] at this
      omega
  · rintro ⟨he, ho⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact collatzShortcut_lt_of_even p0 he
    · rw [h2]
      exact lt_collatzShortcut_of_odd ho
theorem iterate_add_period {n p : ℕ} (hper : collatzShortcut^[p] n = n) (i : ℕ) :
    collatzShortcut^[i + p] n = collatzShortcut^[i] n := by
  rw [Function.iterate_add_apply, hper]
theorem iterate_add_mul_period {n p : ℕ} (hper : collatzShortcut^[p] n = n) (i q : ℕ) :
    collatzShortcut^[i + p * q] n = collatzShortcut^[i] n := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, iterate_add_period hper, ih]
theorem iterate_mod_period {n p : ℕ} (hper : collatzShortcut^[p] n = n) (i : ℕ) :
    collatzShortcut^[i] n = collatzShortcut^[i % p] n := by
  conv_lhs => rw [← Nat.mod_add_div i p]
  exact iterate_add_mul_period hper _ _
theorem iterate_collatzShortcut_one (j : ℕ) : collatzShortcut^[j] 1 ≤ 2 := by
  have h2 : collatzShortcut^[2] 1 = 1 := by decide
  rw [iterate_mod_period h2]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> decide
theorem exists_shortcut_eq_one_of_step :
    ∀ (j x : ℕ), 0 < x → collatzStep^[j] x = 1 → ∃ i, collatzShortcut^[i] x = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x hx h
  rcases j with _ | j
  · exact ⟨0, by simpa using h⟩
  by_cases he : Even x
  · have h1 : collatzStep^[j + 1] x = collatzStep^[j] (collatzShortcut x) := by
      rw [Function.iterate_succ_apply]
      congr 1
      simp [collatzStep, collatzShortcut, he]
    rw [h1] at h
    obtain ⟨i, hi⟩ := ih j (Nat.lt_succ_self j) _ (collatzShortcut_pos hx) h
    exact ⟨i + 1, by rw [Function.iterate_add_apply]; simpa using hi⟩
  · have hstep : collatzStep x = 3 * x + 1 := by simp [collatzStep, he]
    rcases j with _ | j
    · simp [hstep] at h
      omega
    · have h2 : collatzStep^[j + 1 + 1] x = collatzStep^[j] (collatzShortcut x) := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
        congr 1
        have hev : Even (3 * x + 1) := by
          rw [Nat.not_even_iff_odd] at he
          obtain ⟨r, rfl⟩ := he
          exact ⟨3 * r + 2, by ring⟩
        simp [collatzStep, collatzShortcut, hev, he]
      rw [h2] at h
      obtain ⟨i, hi⟩ := ih j (by omega) _ (collatzShortcut_pos hx) h
      exact ⟨i + 1, by rw [Function.iterate_add_apply]; simpa using hi⟩
theorem iterate_ne_one {n p : ℕ} (hn : 2 < n) (hp : 0 < p)
    (hper : collatzShortcut^[p] n = n) (i : ℕ) : collatzShortcut^[i] n ≠ 1 := by
  intro h1
  rw [iterate_mod_period hper] at h1
  have hlt : i % p < p := Nat.mod_lt _ hp
  have hn' : n = collatzShortcut^[p - i % p] 1 := by
    rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hper]
  have := iterate_collatzShortcut_one (p - i % p)
  omega
theorem three_le_iterate {n p : ℕ} (hn : 2 < n) (hp : 0 < p)
    (hper : collatzShortcut^[p] n = n) (i : ℕ) : 3 ≤ collatzShortcut^[i] n := by
  have h1 := iterate_ne_one hn hp hper i
  have h2 := iterate_ne_one hn hp hper (i + 1)
  have h0 := iterate_collatzShortcut_pos (by omega : 0 < n) i
  rw [Function.iterate_succ_apply'] at h2
  by_contra hlt
  have h3 : collatzShortcut^[i] n = 2 := by omega
  rw [h3] at h2
  exact h2 (by decide)
theorem two_pow_71_lt_iterate
    (hB : ∀ k : ℕ, 0 < k → k ≤ (704 * 2 ^ 60) → ∃ s, collatzStep^[s] k = 1) {n p : ℕ} (hn : 2 < n) (hp : 0 < p)
    (hper : collatzShortcut^[p] n = n) (i : ℕ) : (704 * 2 ^ 60) < collatzShortcut^[i] n := by
  by_contra hle
  push Not at hle
  have hpos := iterate_collatzShortcut_pos (by omega : 0 < n) i
  obtain ⟨j, hj⟩ := hB _ hpos hle
  obtain ⟨i', hi'⟩ := exists_shortcut_eq_one_of_step j _ hpos hj
  rw [← Function.iterate_add_apply] at hi'
  exact iterate_ne_one hn hp hper _ hi'
theorem iterate_injOn_of_nodup {n p : ℕ}
    (hnodup : ((List.range p).map (collatzShortcut^[·] n)).Nodup)
    {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : collatzShortcut^[i] n = collatzShortcut^[j] n) : i = j := by
  rw [List.nodup_map_iff_inj_on List.nodup_range] at hnodup
  exact hnodup i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) h
theorem nodup_of_iterate_injOn {n p : ℕ}
    (h : ∀ i < p, ∀ j < p, collatzShortcut^[i] n = collatzShortcut^[j] n → i = j) :
    ((List.range p).map (collatzShortcut^[·] n)).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  exact h i (List.mem_range.mp hi) j (List.mem_range.mp hj) hij
theorem IsMCycle.two_pow_71_lt
    (hB : ∀ k : ℕ, 0 < k → k ≤ (704 * 2 ^ 60) → ∃ s, collatzStep^[s] k = 1) {m n : ℕ} (h : IsMCycle m n) (hn : 2 < n) (i : ℕ) :
    (704 * 2 ^ 60) < collatzShortcut^[i] n := by
  obtain ⟨-, p, hp, hper, -⟩ := h
  exact two_pow_71_lt_iterate hB hn hp hper i
theorem IsMCycle.three_le {m n : ℕ} (h : IsMCycle m n) (hn : 2 < n) (i : ℕ) :
    3 ≤ collatzShortcut^[i] n := by
  obtain ⟨-, p, hp, hper, -⟩ := h
  exact three_le_iterate hn hp hper i
end CollatzMCycles
end

-- Decomposition into runs between local minima (CollatzMCycles/Blocks.lean).
section
open Finset
namespace CollatzMCycles
theorem sum_range_shift_of_periodic {M : Type*} [AddCommMonoid M] (g : ℕ → M) {p : ℕ}
    (hg : ∀ i, g (i + p) = g i) : ∀ r, ∑ i ∈ range p, g (r + i) = ∑ i ∈ range p, g i := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ']
    have h1 : ∀ i, r + 1 + i = r + (i + 1) := fun i => by omega
    have h2 : g (r + (p' + 1)) = g r := hg r
    simp only [h1, h2, Nat.add_zero]
theorem start_eq_sum_blocks (c s : ℕ → ℕ) (hs0 : s 0 = 0) :
    ∀ m, (∀ j < m, s (j + 1) = s j + c j) → s m = ∑ j ∈ range m, c j := by
  intro m
  induction m with
  | zero => intro _; simp [hs0]
  | succ m ih =>
    intro h
    rw [sum_range_succ, ← ih (fun j hj => h j (by omega)), h m (by omega)]
@[to_additive  ]
theorem prod_range_blocks {M : Type*} [CommMonoid M] (g : ℕ → M) (c s : ℕ → ℕ)
    (hs0 : s 0 = 0) :
    ∀ m, (∀ j < m, s (j + 1) = s j + c j) →
      ∏ i ∈ range (s m), g i = ∏ j ∈ range m, ∏ t ∈ range (c j), g (s j + t) := by
  intro m
  induction m with
  | zero => intro _; simp [hs0]
  | succ m ih =>
    intro h
    rw [prod_range_succ, ← ih (fun j hj => h j (by omega)), h m (by omega), prod_range_add]
theorem exists_runs :
    ∀ (p m : ℕ) (f : ℕ → Bool), 0 < p → f 0 = true → f (p - 1) = false → f p = true →
    ((range (p - 1)).filter fun t => f t = false ∧ f (t + 1) = true).card + 1 = m →
    ∃ k l s : ℕ → ℕ, s 0 = 0 ∧ (∀ j, s (j + 1) = s j + k j + l j) ∧ s m = p ∧
      ∀ j < m, 1 ≤ k j ∧ 1 ≤ l j ∧ (∀ t < k j, f (s j + t) = true) ∧
        (∀ t < l j, f (s j + k j + t) = false) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro m f hp h0 hlast hp1 hcard
  have hk_ex : ∃ t, f t = false := ⟨p - 1, hlast⟩
  set k := Nat.find hk_ex with hk_def
  have hk : f k = false := Nat.find_spec hk_ex
  have hk_min : ∀ t < k, f t = true := fun t ht => by
    have := Nat.find_min hk_ex ht
    simpa using this
  have hk_le : k ≤ p - 1 := Nat.find_min' hk_ex hlast
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, h0] at hk
      exact absurd hk (by decide)
    · exact h
  have hkp : k ≤ p := by omega
  have hl_ex : ∃ t, f (k + t) = true :=
    ⟨p - k, by rw [Nat.add_sub_cancel' hkp]; exact hp1⟩
  set l := Nat.find hl_ex with hl_def
  have hl : f (k + l) = true := Nat.find_spec hl_ex
  have hl_min : ∀ t < l, f (k + t) = false := fun t ht => by
    have := Nat.find_min hl_ex ht
    simpa using this
  have hl_le : l ≤ p - k :=
    Nat.find_min' hl_ex (by rw [Nat.add_sub_cancel' hkp]; exact hp1)
  have hl_pos : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, Nat.add_zero, hk] at hl
      exact absurd hl (by decide)
    · exact h
  have hfalse : ∀ t, k ≤ t → t < k + l → f t = false := fun t h1 h2 => by
    have := hl_min (t - k) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  set q := k + l with hq_def
  have hq_pos : 0 < q := by omega
  have hq_le : q ≤ p := by omega
  have hzero : ∀ t < q - 1, ¬ (f t = false ∧ f (t + 1) = true) := by
    rintro t ht ⟨hft, hft1⟩
    have hkt : k ≤ t := by
      by_contra hlt
      push Not at hlt
      rw [hk_min t hlt] at hft
      exact absurd hft (by decide)
    have := hfalse (t + 1) (by omega) (by omega)
    rw [this] at hft1
    exact absurd hft1 (by decide)
  have hone : f (q - 1) = false ∧ f q = true := ⟨hfalse _ (by omega) (by omega), hl⟩
  have hfirst : (∑ t ∈ range q, if f t = false ∧ f (t + 1) = true then 1 else 0) = 1 := by
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hq', sum_range_succ, sum_eq_zero]
    · rw [zero_add, ite_eq_left]
      have : q' = q - 1 := by omega
      rw [this, Nat.sub_add_cancel hq_pos]
      exact hone
    · intro t ht
      rw [ite_eq_right (hzero t (by rw [mem_range] at ht; omega))]
  rcases Nat.lt_or_ge q p with hqp | hqp
  ·
    have hcard' : ((range (p - q - 1)).filter fun t =>
        f (q + t) = false ∧ f (q + t + 1) = true).card + 1 = m - 1 := by
      rw [card_filter] at hcard ⊢
      have hsplit : p - 1 = q + (p - q - 1) := by omega
      rw [hsplit, sum_range_add, hfirst] at hcard
      omega
    obtain ⟨k', l', s', hs0, hs, hsm, hblk⟩ := ih (p - q) (by omega) (m - 1) (fun t => f (q + t))
      (by omega) (by simpa using hl)
      (by show f (q + (p - q - 1)) = false; rw [show q + (p - q - 1) = p - 1 by omega]; exact hlast)
      (by show f (q + (p - q)) = true; rw [Nat.add_sub_cancel' hq_le]; exact hp1) hcard'
    have hm2 : 2 ≤ m := by omega
    refine ⟨fun j => match j with | 0 => k | j + 1 => k' j,
      fun j => match j with | 0 => l | j + 1 => l' j,
      fun j => match j with | 0 => 0 | j + 1 => q + s' j, rfl, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | zero => show q + s' 0 = 0 + k + l; rw [hs0]; omega
      | succ j => show q + s' (j + 1) = q + s' j + k' j + l' j; rw [hs j]; ring
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      show q + s' m' = p
      rw [show m' + 1 - 1 = m' by omega] at hsm
      omega
    · intro j hj
      cases j with
      | zero =>
        refine ⟨hk_pos, hl_pos, fun t ht => ?_, fun t ht => ?_⟩
        · simpa using hk_min t ht
        · simpa using hl_min t ht
      | succ j =>
        obtain ⟨h1, h2, h3, h4⟩ := hblk j (by omega)
        refine ⟨h1, h2, fun t ht => ?_, fun t ht => ?_⟩
        · have := h3 t ht
          simpa [Nat.add_assoc] using this
        · have := h4 t ht
          simpa [Nat.add_assoc] using this
  ·
    have hqp' : q = p := le_antisymm hq_le hqp
    have hm : m = 1 := by
      rw [card_filter] at hcard
      have : (∑ t ∈ range (p - 1), if f t = false ∧ f (t + 1) = true then 1 else 0) = 0 :=
        sum_eq_zero fun t ht => by
          rw [ite_eq_right (hzero t (by rw [mem_range] at ht; omega))]
      omega
    subst hm
    refine ⟨fun _ => k, fun _ => l, fun j => j * (k + l), by simp, fun j => by ring, ?_, ?_⟩
    · show 1 * (k + l) = p
      omega
    · intro j hj
      have : j = 0 := by omega
      subst this
      exact ⟨hk_pos, hl_pos, fun t ht => by simpa using hk_min t ht,
        fun t ht => by simpa using hl_min t ht⟩
theorem odd_run_pow {n₀ s k : ℕ} (hodd : ∀ t < k, Odd (collatzShortcut^[s + t] n₀)) :
    ∀ t ≤ k, 2 ^ t * (collatzShortcut^[s + t] n₀ + 1) =
      3 ^ t * (collatzShortcut^[s] n₀ + 1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := two_mul_collatzShortcut_add_one_of_odd (hodd t (by omega))
    rw [← Nat.add_assoc, Function.iterate_succ_apply', pow_succ, pow_succ]
    calc 2 ^ t * 2 * (collatzShortcut (collatzShortcut^[s + t] n₀) + 1)
        = 2 ^ t * (2 * (collatzShortcut (collatzShortcut^[s + t] n₀) + 1)) := by ring
      _ = 2 ^ t * (3 * (collatzShortcut^[s + t] n₀ + 1)) := by rw [h2]
      _ = 3 * (2 ^ t * (collatzShortcut^[s + t] n₀ + 1)) := by ring
      _ = 3 * (3 ^ t * (collatzShortcut^[s] n₀ + 1)) := by rw [h1]
      _ = 3 ^ t * 3 * (collatzShortcut^[s] n₀ + 1) := by ring
theorem even_run_div {n₀ s l : ℕ} (heven : ∀ t < l, Even (collatzShortcut^[s + t] n₀)) :
    ∀ t ≤ l, collatzShortcut^[s + t] n₀ = collatzShortcut^[s] n₀ / 2 ^ t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, Function.iterate_succ_apply',
      collatzShortcut_of_even (heven t (by omega)), ih (by omega), Nat.div_div_eq_div_mul,
      pow_succ]
theorem pow_dvd_of_even_div {P : ℕ} : ∀ l, (∀ t < l, Even (P / 2 ^ t)) → 2 ^ l ∣ P := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro h
    have hl := ih fun t ht => h t (by omega)
    have := h l (by omega)
    rw [pow_succ]
    exact (Nat.dvd_div_iff_mul_dvd hl).mp (even_iff_two_dvd.mp this)
theorem block_arith {n₀ s k l : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ l)
    (hodd : ∀ t < k, Odd (collatzShortcut^[s + t] n₀))
    (heven : ∀ t < l, Even (collatzShortcut^[s + k + t] n₀)) :
    ∃ a, Odd a ∧
      (∀ t < k, Odd (collatzShortcut^[s + t] n₀) ∧
        2 ^ t * (collatzShortcut^[s + t] n₀ + 1) = 3 ^ t * (2 ^ k * a)) ∧
      (∀ t < l, Even (collatzShortcut^[s + k + t] n₀) ∧
        collatzShortcut^[s + k + t] n₀ = (3 ^ k * a - 1) / 2 ^ t) := by
  have hk' := odd_run_pow hodd k le_rfl
  have hdvd : 2 ^ k ∣ collatzShortcut^[s] n₀ + 1 := by
    have : 2 ^ k ∣ 3 ^ k * (collatzShortcut^[s] n₀ + 1) := ⟨_, hk'.symm⟩
    exact (Nat.Coprime.pow k k (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left this
  obtain ⟨a, ha⟩ := hdvd
  have hpeak : collatzShortcut^[s + k] n₀ + 1 = 3 ^ k * a := by
    have h2 : (0 : ℕ) < 2 ^ k := by positivity
    apply Nat.eq_of_mul_eq_mul_left h2
    rw [hk', ha]
    ring
  have hev0 : Even (collatzShortcut^[s + k] n₀) := by simpa using heven 0 hl
  have ha_odd : Odd a := by
    have : Odd (3 ^ k * a) := by rw [← hpeak]; exact hev0.add_one
    exact (Nat.odd_mul.mp this).2
  refine ⟨a, ha_odd, fun t ht => ⟨hodd t ht, ?_⟩, fun t ht => ⟨heven t ht, ?_⟩⟩
  · rw [odd_run_pow hodd t ht.le, ha]
  · rw [even_run_div heven t ht.le, ← hpeak, Nat.add_sub_cancel]
structure MCycleData (m : ℕ) [NeZero m] where
  n₀ : ℕ
  p : ℕ
  p_pos : 0 < p
  periodic : collatzShortcut^[p] n₀ = n₀
  nodup : ((List.range p).map (collatzShortcut^[·] n₀)).Nodup
  k : Fin m → ℕ
  l : Fin m → ℕ
  a : Fin m → ℕ
  start : ℕ → ℕ
  start_zero : start 0 = 0
  start_succ : ∀ j : Fin m, start (j.val + 1) = start j.val + k j + l j
  start_last : start m = p
  k_pos : ∀ j, 1 ≤ k j
  l_pos : ∀ j, 1 ≤ l j
  a_odd : ∀ j, Odd (a j)
  odd_step : ∀ j (t : ℕ), t < k j → Odd (collatzShortcut^[start j + t] n₀) ∧
      2 ^ t * (collatzShortcut^[start j + t] n₀ + 1) = 3 ^ t * (2 ^ k j * a j)
  even_step : ∀ j (t : ℕ), t < l j → Even (collatzShortcut^[start j + k j + t] n₀) ∧
      collatzShortcut^[start j + k j + t] n₀ = (3 ^ k j * a j - 1) / 2 ^ t
  lower : ∀ i, (704 * 2 ^ 60) < collatzShortcut^[i] n₀
namespace MCycleData
variable {m : ℕ} [NeZero m] (D : MCycleData m)
def x (i : ℕ) : ℕ := collatzShortcut^[i] D.n₀
def nmin (j : Fin m) : ℕ := D.x (D.start j)
def peak (j : Fin m) : ℕ := D.x (D.start j + D.k j)
def K : ℕ := ∑ j, D.k j
def L : ℕ := ∑ j, D.l j
theorem x_succ (i : ℕ) : D.x (i + 1) = collatzShortcut (D.x i) :=
  Function.iterate_succ_apply' _ _ _
theorem x_add_p (i : ℕ) : D.x (i + D.p) = D.x i := iterate_add_period D.periodic i
theorem x_p : D.x D.p = D.x 0 := by simpa using D.x_add_p 0
theorem x_gt (i : ℕ) : (704 * 2 ^ 60) < D.x i := D.lower i
theorem x_pos (i : ℕ) : 0 < D.x i := lt_trans (by positivity) (D.x_gt i)
theorem x_injOn {i j : ℕ} (hi : i < D.p) (hj : j < D.p) (h : D.x i = D.x j) : i = j :=
  iterate_injOn_of_nodup D.nodup hi hj h
theorem nmin_odd (j : Fin m) : Odd (D.nmin j) := by
  have h := (D.odd_step j 0 (D.k_pos j)).1
  simpa [nmin, x] using h
theorem nmin_add_one (j : Fin m) : D.nmin j + 1 = 2 ^ D.k j * D.a j := by
  have h := (D.odd_step j 0 (D.k_pos j)).2
  simpa [nmin, x] using h
theorem peak_even (j : Fin m) : Even (D.peak j) := by
  have h := (D.even_step j 0 (D.l_pos j)).1
  simpa [peak, x] using h
theorem peak_eq (j : Fin m) : D.peak j = 3 ^ D.k j * D.a j - 1 := by
  have h := (D.even_step j 0 (D.l_pos j)).2
  simpa [peak, x] using h
theorem a_pos (j : Fin m) : 0 < D.a j := by
  have h := D.nmin_add_one j
  rcases Nat.eq_zero_or_pos (D.a j) with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    omega
  · exact h0
theorem one_le_three_pow_mul (j : Fin m) : 1 ≤ 3 ^ D.k j * D.a j :=
  Nat.mul_pos (by positivity) (D.a_pos j)
theorem peak_add_one (j : Fin m) : D.peak j + 1 = 3 ^ D.k j * D.a j := by
  rw [peak_eq]
  have := D.one_le_three_pow_mul j
  omega
theorem nmin_gt (j : Fin m) : (704 * 2 ^ 60) < D.nmin j := D.x_gt _
theorem nmin_pos (j : Fin m) : 0 < D.nmin j := D.x_pos _
theorem x_odd_step_add_one (j : Fin m) (t : ℕ) (ht : t < D.k j) :
    D.x (D.start j + t) + 1 = 3 ^ t * 2 ^ (D.k j - t) * D.a j := by
  have h : 2 ^ t * (D.x (D.start j + t) + 1) = 3 ^ t * (2 ^ D.k j * D.a j) :=
    (D.odd_step j t ht).2
  have hk : D.k j = t + (D.k j - t) := by omega
  rw [hk, pow_add] at h
  have h2 : (0 : ℕ) < 2 ^ t := by positivity
  apply Nat.eq_of_mul_eq_mul_left h2
  rw [h]
  ring
theorem x_odd_step (j : Fin m) (t : ℕ) (ht : t < D.k j) : Odd (D.x (D.start j + t)) :=
  (D.odd_step j t ht).1
theorem x_even_step (j : Fin m) (t : ℕ) (ht : t < D.l j) :
    Even (D.x (D.start j + D.k j + t)) :=
  (D.even_step j t ht).1
theorem x_even_step_eq (j : Fin m) (t : ℕ) (ht : t ≤ D.l j) :
    D.x (D.start j + D.k j + t) = (3 ^ D.k j * D.a j - 1) / 2 ^ t := by
  rcases Nat.lt_or_ge t (D.l j) with h | h
  · exact (D.even_step j t h).2
  · have ht' : t = D.l j := le_antisymm ht h
    subst ht'
    obtain ⟨l', hl'⟩ : ∃ l', D.l j = l' + 1 := ⟨D.l j - 1, by have := D.l_pos j; omega⟩
    have h1 : Even (D.x (D.start j + D.k j + l')) ∧
        D.x (D.start j + D.k j + l') = (3 ^ D.k j * D.a j - 1) / 2 ^ l' :=
      D.even_step j l' (by omega)
    rw [hl', ← Nat.add_assoc, x_succ, collatzShortcut_of_even h1.1, h1.2,
      Nat.div_div_eq_div_mul, pow_succ]
theorem two_pow_l_dvd (j : Fin m) : 2 ^ D.l j ∣ 3 ^ D.k j * D.a j - 1 :=
  pow_dvd_of_even_div _ fun t ht => by
    have h := D.even_step j t ht
    rw [← h.2]
    exact h.1
theorem nmin_succ_eq (j : Fin m) : D.nmin (j + 1) = D.x (D.start j + D.k j + D.l j) := by
  rw [← D.start_succ j]
  unfold nmin
  have hval : ((j + 1 : Fin m) : ℕ) = (j.val + 1) % m := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [hval]
  rcases Nat.lt_or_ge (j.val + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have hm : j.val + 1 = m := le_antisymm j.isLt h
    rw [hm, Nat.mod_self, D.start_zero, D.start_last]
    exact D.x_p.symm
theorem nmin_succ (j : Fin m) : D.nmin (j + 1) = (3 ^ D.k j * D.a j - 1) / 2 ^ D.l j := by
  rw [nmin_succ_eq]
  exact D.x_even_step_eq j _ le_rfl
theorem two_pow_l_mul_nmin_succ (j : Fin m) :
    2 ^ D.l j * D.nmin (j + 1) = 3 ^ D.k j * D.a j - 1 := by
  rw [nmin_succ]
  exact Nat.mul_div_cancel' (D.two_pow_l_dvd j)
def c (i : ℕ) : ℕ := if h : i < m then D.k ⟨i, h⟩ + D.l ⟨i, h⟩ else 0
theorem start_succ' (i : ℕ) (hi : i < m) : D.start (i + 1) = D.start i + D.c i := by
  simp only [c, dite_eq_left hi]
  rw [← Nat.add_assoc]
  exact D.start_succ ⟨i, hi⟩
theorem sum_c : ∑ i ∈ range m, D.c i = ∑ j : Fin m, (D.k j + D.l j) := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [c, j.isLt]
theorem sum_start : ∑ j : Fin m, (D.k j + D.l j) = D.p := by
  rw [← sum_c, ← start_eq_sum_blocks D.c D.start D.start_zero m (fun j hj => D.start_succ' j hj),
    D.start_last]
theorem K_add_L : D.K + D.L = D.p := by
  rw [K, L, ← sum_add_distrib]
  exact D.sum_start
@[to_additive
]
theorem prod_range_p {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ i ∈ range D.p, g i =
      ∏ j : Fin m, ((∏ t ∈ range (D.k j), g (D.start j + t)) *
        ∏ t ∈ range (D.l j), g (D.start j + D.k j + t)) := by
  rw [← D.start_last,
    prod_range_blocks g D.c D.start D.start_zero m (fun j hj => D.start_succ' j hj),
    Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [c, dite_eq_left j.isLt, Fin.eta, prod_range_add]
  simp only [Nat.add_assoc]
end MCycleData
theorem exists_even_odd {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : collatzShortcut^[p] n = n) :
    ∃ i, Even (collatzShortcut^[i] n) ∧ Odd (collatzShortcut^[i + 1] n) := by
  have hev : ∃ i, Even (collatzShortcut^[i] n) := by
    by_contra hall
    push Not at hall
    have hmono : ∀ i, n + i ≤ collatzShortcut^[i] n := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have := lt_collatzShortcut_of_odd (hall i)
        rw [Function.iterate_succ_apply']
        omega
    have := hmono p
    rw [hper] at this
    omega
  have hod : ∃ i, Odd (collatzShortcut^[i] n) := by
    by_contra hall
    push Not at hall
    have hmono : ∀ i, collatzShortcut^[i] n + i ≤ n := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have := collatzShortcut_lt_of_even (iterate_collatzShortcut_pos hn i) (hall i)
        rw [Function.iterate_succ_apply']
        omega
    have := hmono (n + 1)
    omega
  obtain ⟨i₁, h₁⟩ := hev
  obtain ⟨i₂, h₂⟩ := hod
  have hex : ∃ t, Odd (collatzShortcut^[i₁ + t] n) := by
    refine ⟨(p - i₁ % p) + i₂, ?_⟩
    have hd := Nat.mod_add_div i₁ p
    have hl := Nat.mod_lt i₁ hp
    have : i₁ + ((p - i₁ % p) + i₂) = i₂ + p * (i₁ / p + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [this, iterate_add_mul_period hper]
    exact h₂
  classical
  have ht₀ : Odd (collatzShortcut^[i₁ + Nat.find hex] n) := Nat.find_spec hex
  have ht₀pos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, Nat.add_zero] at ht₀
    exact (Nat.not_even_iff_odd.mpr ht₀) h₁
  refine ⟨i₁ + (Nat.find hex - 1), ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rwa [Nat.not_odd_iff_even] at this
  · rw [show i₁ + (Nat.find hex - 1) + 1 = i₁ + Nat.find hex by omega]
    exact ht₀
theorem IsMCycle.ne_zero {m n : ℕ} (h : IsMCycle m n) : m ≠ 0 := by
  obtain ⟨hn, p, hp, hper, -, hcard⟩ := h
  obtain ⟨i, hi⟩ := exists_even_odd hn hp hper
  intro hm
  rw [hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  apply hcard (Finset.mem_range.mpr (Nat.mod_lt i hp))
  rw [localMin_iff hn, ← iterate_mod_period hper i]
  have : collatzShortcut^[i % p + 1] n = collatzShortcut^[i + 1] n := by
    rw [iterate_mod_period hper (i % p + 1), iterate_mod_period hper (i + 1), Nat.mod_add_mod]
  rw [this]
  exact hi
theorem IsMCycle.nonempty_mCycleData
    (hB : ∀ k : ℕ, 0 < k → k ≤ (704 * 2 ^ 60) → ∃ s, collatzStep^[s] k = 1) {m n : ℕ} [NeZero m] (h : IsMCycle m n) (hn : 2 < n) :
    Nonempty (MCycleData m) := by
  obtain ⟨hn0, p, hp, hper, hnodup, hcard⟩ := h
  obtain ⟨i₀, hi₀e, hi₀o⟩ := exists_even_odd hn0 hp hper
  set r := i₀ + 1 with hr
  set y : ℕ → ℕ := fun t => collatzShortcut^[r + t] n with hy
  have hy_iter : ∀ t, collatzShortcut^[t] (y 0) = y t := fun t => by
    show collatzShortcut^[t] (collatzShortcut^[r + 0] n) = collatzShortcut^[r + t] n
    rw [Nat.add_zero, ← Function.iterate_add_apply, Nat.add_comm]
  have hy_per : collatzShortcut^[p] (y 0) = y 0 := by
    rw [hy_iter]
    show collatzShortcut^[r + p] n = collatzShortcut^[r + 0] n
    rw [iterate_add_period hper, Nat.add_zero]
  have hy_nodup : ((List.range p).map (collatzShortcut^[·] (y 0))).Nodup := by
    apply nodup_of_iterate_injOn
    intro i hi j hj hij
    rw [hy_iter, hy_iter] at hij
    have hmod : (r + i) % p = (r + j) % p :=
      iterate_injOn_of_nodup hnodup (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
        (by rw [← iterate_mod_period hper, ← iterate_mod_period hper]; exact hij)
    have h2 : i % p = j % p := Nat.ModEq.add_left_cancel' r hmod
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  let f : ℕ → Bool := fun t => decide (Odd (y t))
  have hf_true : ∀ t, f t = true ↔ Odd (y t) := fun t => by simp [f]
  have hf_false : ∀ t, f t = false ↔ Even (y t) := fun t => by simp [f, Nat.not_odd_iff_even]
  have hf0 : f 0 = true := (hf_true 0).mpr (by
    show Odd (collatzShortcut^[r + 0] n)
    rw [Nat.add_zero]
    exact hi₀o)
  have hf_last : f (p - 1) = false := (hf_false _).mpr (by
    show Even (collatzShortcut^[r + (p - 1)] n)
    rw [show r + (p - 1) = i₀ + p by omega, iterate_add_period hper]
    exact hi₀e)
  have hfp : f p = true := (hf_true p).mpr (by
    show Odd (collatzShortcut^[r + p] n)
    rw [iterate_add_period hper]
    exact hi₀o)
  have hcount : ((range (p - 1)).filter fun t => f t = false ∧ f (t + 1) = true).card + 1 = m := by
    have h1 : ((range p).filter fun i => collatzShortcut^[i + 1] n < collatzShortcut^[i] n ∧
          collatzShortcut^[i + 1] n < collatzShortcut^[i + 2] n) =
        (range p).filter fun i => Even (collatzShortcut^[i] n) ∧ Odd (collatzShortcut^[i + 1] n) :=
      Finset.filter_congr fun i _ => localMin_iff hn0 i
    rw [h1, card_filter] at hcard
    set g : ℕ → ℕ := fun i =>
      if Even (collatzShortcut^[i] n) ∧ Odd (collatzShortcut^[i + 1] n) then 1 else 0 with hg
    have hg_per : ∀ i, g (i + p) = g i := fun i => by
      simp only [hg]
      rw [iterate_add_period hper, show i + p + 1 = i + 1 + p by omega, iterate_add_period hper]
    rw [← sum_range_shift_of_periodic g hg_per r] at hcard
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [hp', sum_range_succ] at hcard
    have hlast : g (r + p') = 1 := by
      simp only [hg]
      rw [ite_eq_left]
      constructor
      · rw [show r + p' = i₀ + p by omega, iterate_add_period hper]
        exact hi₀e
      · rw [show r + p' + 1 = r + p by omega, iterate_add_period hper]
        exact hi₀o
    rw [hlast] at hcard
    rw [card_filter, show p - 1 = p' by omega, ← hcard]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [hg]
    have e1 : (f t = false ∧ f (t + 1) = true) ↔
        (Even (collatzShortcut^[r + t] n) ∧ Odd (collatzShortcut^[r + t + 1] n)) := by
      rw [hf_false, hf_true]
      exact Iff.rfl
    by_cases hc : f t = false ∧ f (t + 1) = true
    · rw [ite_eq_left hc, ite_eq_left (e1.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (e1.mpr h))]
  obtain ⟨k, l, s, hs0, hs, hsm, hblk⟩ := exists_runs p m f hp hf0 hf_last hfp hcount
  have hodd : ∀ j : Fin m, ∀ t < k j, Odd (collatzShortcut^[s j + t] (y 0)) :=
    fun j t ht => by rw [hy_iter]; exact (hf_true _).mp ((hblk j j.isLt).2.2.1 t ht)
  have heven : ∀ j : Fin m, ∀ t < l j, Even (collatzShortcut^[s j + k j + t] (y 0)) :=
    fun j t ht => by rw [hy_iter]; exact (hf_false _).mp ((hblk j j.isLt).2.2.2 t ht)
  have hblk' : ∀ j : Fin m, ∃ a, Odd a ∧
      (∀ t < k j, Odd (collatzShortcut^[s j + t] (y 0)) ∧
        2 ^ t * (collatzShortcut^[s j + t] (y 0) + 1) = 3 ^ t * (2 ^ k j * a)) ∧
      (∀ t < l j, Even (collatzShortcut^[s j + k j + t] (y 0)) ∧
        collatzShortcut^[s j + k j + t] (y 0) = (3 ^ k j * a - 1) / 2 ^ t) :=
    fun j => block_arith (hblk j j.isLt).1 (hblk j j.isLt).2.1 (hodd j) (heven j)
  choose a ha_odd hodd_step heven_step using hblk'
  refine ⟨⟨y 0, p, hp, hy_per, hy_nodup, fun j => k j, fun j => l j, a, s, hs0, fun j => hs j, hsm,
    fun j => (hblk j j.isLt).1, fun j => (hblk j j.isLt).2.1, ha_odd, hodd_step, heven_step,
    fun i => ?_⟩⟩
  rw [hy_iter]
  exact two_pow_71_lt_iterate hB hn hp hper _
end CollatzMCycles
end

-- Rotation with lower bounds on suffix odd counts (CollatzMCycles/Raney.lean).
section
namespace CollatzMCycles
namespace Raney
open Finset
variable {m : ℕ} [NeZero m]
def cyc (k : Fin m → ℕ) (j : ℕ) : ℕ := k (Fin.ofNat m j)
def psum (k : Fin m → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, cyc k j
lemma psum_add (k : Fin m → ℕ) (a b : ℕ) :
    psum k (a + b) = psum k a + ∑ j ∈ range b, cyc k (a + j) := by
  unfold psum; exact Finset.sum_range_add _ a b
lemma ofNat_val (j : Fin m) : Fin.ofNat m (j : ℕ) = j := by
  rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
lemma sum_window (k : Fin m → ℕ) (i : ℕ) :
    ∑ j ∈ range m, cyc k (i + j) = ∑ j, k j := by
  rw [Finset.sum_range]
  unfold cyc
  have : ∀ j : Fin m, Fin.ofNat m (i + (j : ℕ)) = Fin.ofNat m i + j := by
    intro j; rw [Fin.ofNat_add]
  simp_rw [this]
  exact Equiv.sum_comp (Equiv.addLeft (Fin.ofNat m i)) k
lemma psum_add_m (k : Fin m → ℕ) (i : ℕ) :
    psum k (i + m) = psum k i + ∑ j, k j := by
  rw [psum_add, sum_window]
def disc (k : Fin m → ℕ) (i : ℕ) : ℤ :=
  (m : ℤ) * (psum k i : ℤ) - (i : ℤ) * ((∑ j, k j : ℕ) : ℤ)
lemma disc_add_m (k : Fin m → ℕ) (i : ℕ) : disc k (i + m) = disc k i := by
  unfold disc; rw [psum_add_m]; push_cast; ring
lemma disc_add_mul_m (k : Fin m → ℕ) (i n : ℕ) : disc k (i + n * m) = disc k i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← add_assoc, disc_add_m, ih]
lemma disc_mod (k : Fin m → ℕ) (i : ℕ) : disc k i = disc k (i % m) := by
  conv_lhs => rw [← Nat.mod_add_div i m, mul_comm]
  exact disc_add_mul_m k _ _
lemma sum_rotate (k : Fin m → ℕ) (r : Fin m) : ∑ j, k (r + j) = ∑ j, k j :=
  Equiv.sum_comp (Equiv.addLeft r) k
theorem exists_rotation (k : Fin m → ℕ) :
    ∃ r : Fin m, ∀ t : ℕ, 1 ≤ t → t ≤ m →
      t * (∑ j, k j) ≤ m * ∑ u ∈ range t, k (r + Fin.ofNat m (m - t + u)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨r, hr, hmax⟩ :=
    Finset.exists_max_image (range m) (disc k) (nonempty_range_iff.mpr hm.ne')
  have hmax' : ∀ i, disc k i ≤ disc k r := fun i => by
    rw [disc_mod k i]
    exact hmax _ (mem_range.mpr (Nat.mod_lt _ hm))
  refine ⟨Fin.ofNat m r, fun t ht1 htm => ?_⟩
  have hsuf : ∑ u ∈ range t, k (Fin.ofNat m r + Fin.ofNat m (m - t + u))
      = ∑ u ∈ range t, cyc k (r + (m - t) + u) := by
    apply Finset.sum_congr rfl
    intro u _
    unfold cyc
    congr 1
    rw [Fin.ofNat_add, Fin.val_ofNat]
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_mod, add_assoc]
  have hS : psum k (r + m) =
      psum k (r + (m - t)) + ∑ u ∈ range t, cyc k (r + (m - t) + u) := by
    have : r + m = (r + (m - t)) + t := by omega
    rw [this, psum_add]
  rw [hsuf]
  have hD1 := hmax' (r + (m - t))
  have hD2 : disc k (r + m) = disc k r := disc_add_m k r
  unfold disc at hD1 hD2
  rw [hS] at hD2
  push_cast [Nat.cast_sub htm] at hD1 hD2
  zify
  nlinarith [hD1, hD2]
theorem exists_rotation_filter (k : Fin m → ℕ) :
    ∃ r : Fin m, ∀ t : ℕ, 1 ≤ t → t ≤ m →
      t * (∑ j, k j) ≤
        m * ∑ j ∈ univ.filter (fun j : Fin m => m - t ≤ (j : ℕ)), k (r + j) := by
  obtain ⟨r, hr⟩ := exists_rotation k
  refine ⟨r, fun t ht1 htm => ?_⟩
  refine (hr t ht1 htm).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_nbij' (fun u => Fin.ofNat m (m - t + u)) (fun j => (j : ℕ) - (m - t))
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_range] at hu
    simp only [mem_filter, mem_univ, true_and, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_range]
    have := j.isLt; omega
  · intro u hu
    simp only [mem_range] at hu
    simp only [Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have := j.isLt
    apply Fin.ext
    simp only [Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro u _; rfl
end Raney
namespace MCycleData
variable {m : ℕ} [NeZero m] (D : MCycleData m)
theorem start_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : D.start a ≤ D.start b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [D.start_succ' b (by omega)]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)
theorem start_le_p {a : ℕ} (ha : a ≤ m) : D.start a ≤ D.p := by
  rw [← D.start_last]; exact D.start_mono ha le_rfl
theorem c_eq (i : ℕ) (hi : i < m) : D.c i = D.k ⟨i, hi⟩ + D.l ⟨i, hi⟩ := by
  simp [c, hi]
theorem x_shift (s i : ℕ) : collatzShortcut^[i] (D.x s) = D.x (i + s) := by
  unfold x; rw [← Function.iterate_add_apply]
def rstart (r : Fin m) (j : ℕ) : ℕ :=
  if r.val + j ≤ m then D.start (r.val + j) - D.start r
  else D.start (r.val + j - m) + (D.p - D.start r)
theorem rstart_zero (r : Fin m) : D.rstart r 0 = 0 := by
  simp [rstart, r.isLt.le]
theorem rstart_last (r : Fin m) : D.rstart r m = D.p := by
  have hp := D.start_le_p r.isLt.le
  unfold rstart
  split_ifs with h
  · have hr : r.val = 0 := by omega
    rw [hr, Nat.zero_add, D.start_last, D.start_zero, Nat.sub_zero]
  · rw [show r.val + m - m = r.val by omega]
    omega
omit [NeZero m] in
theorem val_add_fin (r j : Fin m) :
    ((r + j : Fin m) : ℕ) = if r.val + j.val < m then r.val + j.val else r.val + j.val - m := by
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
theorem rstart_succ (r j : Fin m) :
    D.rstart r (j.val + 1) = D.rstart r j.val + D.k (r + j) + D.l (r + j) := by
  have hj := j.isLt
  have hr := r.isLt
  unfold rstart
  by_cases h1 : r.val + (j.val + 1) ≤ m
  · have h2 : r.val + j.val ≤ m := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [← Nat.add_assoc, D.start_succ' _ (by omega), D.c_eq _ (by omega)]
    have hmono := D.start_mono (Nat.le_add_right r.val j.val) h2
    have hidx : (r + j : Fin m) = ⟨r.val + j.val, by omega⟩ := by
      apply Fin.ext; rw [val_add_fin]; simp only [show r.val + j.val < m by omega, ↓reduceIte]
    rw [hidx]
    omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.val + j.val ≤ m
    ·
      have heq : r.val + j.val = m := by omega
      simp only [h2, ↓reduceIte]
      rw [heq, D.start_last]
      have hidx : (r + j : Fin m) = ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := by
        apply Fin.ext; rw [val_add_fin]; simp [heq]
      rw [hidx, show r.val + (j.val + 1) - m = 0 + 1 by omega, D.start_succ' 0 (by omega),
        D.start_zero, D.c_eq 0 (by omega)]
      omega
    · simp only [h2, ↓reduceIte]
      rw [show r.val + (j.val + 1) - m = (r.val + j.val - m) + 1 by omega,
        D.start_succ' _ (by omega), D.c_eq _ (by omega)]
      have hidx : (r + j : Fin m) = ⟨r.val + j.val - m, by omega⟩ := by
        apply Fin.ext; rw [val_add_fin]; simp only [show ¬ r.val + j.val < m by omega, ↓reduceIte]
      rw [hidx]
      omega
theorem x_rstart (r j : Fin m) (t : ℕ) :
    D.x (D.rstart r j.val + t + D.start r) = D.x (D.start ((r + j : Fin m) : ℕ) + t) := by
  have hj := j.isLt
  have hr := r.isLt
  unfold rstart
  by_cases h1 : r.val + j.val ≤ m
  · simp only [h1, ↓reduceIte]
    have hmono := D.start_mono (Nat.le_add_right r.val j.val) h1
    rw [show D.start (r.val + j.val) - D.start r + t + D.start r = D.start (r.val + j.val) + t by
      omega]
    by_cases h2 : r.val + j.val < m
    · rw [val_add_fin]; simp only [h2, ↓reduceIte]
    · have heq : r.val + j.val = m := by omega
      rw [val_add_fin]; simp only [h2, ↓reduceIte]
      rw [heq, Nat.sub_self, D.start_zero, D.start_last, Nat.zero_add, Nat.add_comm, D.x_add_p]
  · simp only [h1, ↓reduceIte]
    rw [val_add_fin]; simp only [show ¬ r.val + j.val < m by omega, ↓reduceIte]
    have := D.start_le_p r.isLt.le
    rw [show D.start (r.val + j.val - m) + (D.p - D.start r) + t + D.start r =
      (D.start (r.val + j.val - m) + t) + D.p by omega, D.x_add_p]
def rotate (r : Fin m) : MCycleData m where
  n₀ := D.x (D.start r)
  p := D.p
  p_pos := D.p_pos
  periodic := by rw [D.x_shift, Nat.add_comm, D.x_add_p]
  nodup := by
    apply nodup_of_iterate_injOn
    intro i hi j hj hij
    rw [D.x_shift, D.x_shift] at hij
    have hmod : (i + D.start r) % D.p = (j + D.start r) % D.p := by
      apply D.x_injOn (Nat.mod_lt _ D.p_pos) (Nat.mod_lt _ D.p_pos)
      unfold x at hij ⊢
      rw [← iterate_mod_period D.periodic, ← iterate_mod_period D.periodic]
      exact hij
    have h2 : i % D.p = j % D.p := Nat.ModEq.add_right_cancel' (D.start r) hmod
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  k := fun j => D.k (r + j)
  l := fun j => D.l (r + j)
  a := fun j => D.a (r + j)
  start := D.rstart r
  start_zero := D.rstart_zero r
  start_succ := D.rstart_succ r
  start_last := D.rstart_last r
  k_pos := fun j => D.k_pos _
  l_pos := fun j => D.l_pos _
  a_odd := fun j => D.a_odd _
  odd_step := fun j t ht => by
    rw [D.x_shift, D.x_rstart]
    exact D.odd_step (r + j) t ht
  even_step := fun j t ht => by
    rw [D.x_shift, Nat.add_assoc (D.rstart r j), D.x_rstart, ← Nat.add_assoc]
    exact D.even_step (r + j) t ht
  lower := fun i => by rw [D.x_shift]; exact D.lower _
@[simp] theorem rotate_p (r : Fin m) : (D.rotate r).p = D.p := rfl
@[simp] theorem rotate_k (r j : Fin m) : (D.rotate r).k j = D.k (r + j) := rfl
@[simp] theorem rotate_l (r j : Fin m) : (D.rotate r).l j = D.l (r + j) := rfl
@[simp] theorem rotate_a (r j : Fin m) : (D.rotate r).a j = D.a (r + j) := rfl
@[simp] theorem rotate_K (r : Fin m) : (D.rotate r).K = D.K :=
  Raney.sum_rotate D.k r
@[simp] theorem rotate_L (r : Fin m) : (D.rotate r).L = D.L :=
  Raney.sum_rotate D.l r
@[simp] theorem rotate_x (r : Fin m) (i : ℕ) : (D.rotate r).x i = D.x (i + D.start r) :=
  D.x_shift _ _
@[simp] theorem rotate_nmin (r j : Fin m) : (D.rotate r).nmin j = D.nmin (r + j) := by
  show (D.rotate r).x (D.rstart r j) = D.x (D.start ((r + j : Fin m) : ℕ))
  have := D.x_rstart r j 0
  rw [Nat.add_zero, Nat.add_zero] at this
  rw [rotate_x, this]
@[simp] theorem rotate_peak (r j : Fin m) : (D.rotate r).peak j = D.peak (r + j) := by
  show (D.rotate r).x (D.rstart r j + D.k (r + j)) =
    D.x (D.start ((r + j : Fin m) : ℕ) + D.k (r + j))
  rw [rotate_x, D.x_rstart]
theorem exists_rotate (r : Fin m) :
    ∃ D' : MCycleData m, D'.p = D.p ∧ D'.K = D.K ∧ D'.L = D.L ∧
      (∀ j, D'.k j = D.k (r + j)) ∧ (∀ j, D'.l j = D.l (r + j)) ∧ (∀ j, D'.a j = D.a (r + j)) ∧
      (∀ j, D'.nmin j = D.nmin (r + j)) ∧ (∀ j, D'.peak j = D.peak (r + j)) :=
  ⟨D.rotate r, rfl, D.rotate_K r, D.rotate_L r, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    D.rotate_nmin r, D.rotate_peak r⟩
theorem exists_raney :
    ∃ D' : MCycleData m, D'.p = D.p ∧ D'.K = D.K ∧ D'.L = D.L ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ m →
        t * D'.K ≤ m * ∑ u ∈ Finset.range t, D'.k (Fin.ofNat m (m - t + u)) := by
  obtain ⟨r, hr⟩ := Raney.exists_rotation D.k
  exact ⟨D.rotate r, rfl, D.rotate_K r, D.rotate_L r, fun t ht1 htm => by
    rw [rotate_K]; exact hr t ht1 htm⟩
end MCycleData
end CollatzMCycles
end

-- Certified logarithm enclosures (CollatzMCycles/LogBounds.lean).
section
namespace CollatzMCycles
namespace LogBounds
open Real Finset
noncomputable def δ : ℝ := Real.logb 2 3
theorem δ_def : δ = Real.log 3 / Real.log 2 := rfl
def ln2_lo : ℚ :=
  583975344386936258977467544946630882142858664240265691522820761741 /
  842498333348457493583344221469363458551160763204392890034487820288
def ln2_hi : ℚ :=
  583975344386936258977467544946630882142858664240265691522820761787 /
  842498333348457493583344221469363458551160763204392890034487820288
def ln3_lo : ℚ :=
  1851158044398033779581578997151565645157910784539172013517317963411 /
  1684996666696914987166688442938726917102321526408785780068975640576
def ln3_hi : ℚ :=
  1851158044398033779581578997151565645157910784539172013517317963503 /
  1684996666696914987166688442938726917102321526408785780068975640576
def delta_lo : ℚ :=
  2670656530554754882264608135970714174812783383528749517525579880575 /
  1684996666696914987166688442938726917102321526408785780068975640576
def delta_hi : ℚ :=
  333832066319344360283076016996339271851597922941093689690697485115 /
  210624583337114373395836055367340864637790190801098222508621955072
noncomputable def mercTerm (x : ℝ) (k : ℕ) : ℝ := 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)
theorem partial_le_of_hasSum {x S : ℝ} (hx0 : 0 ≤ x)
    (hS : HasSum (mercTerm x) S) (N : ℕ) :
    ∑ k ∈ range N, mercTerm x k ≤ S :=
  sum_le_hasSum (range N) (fun k _ => by unfold mercTerm; positivity) hS
theorem hasSum_le_partial_add_tail {x S : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hS : HasSum (mercTerm x) S) (N : ℕ) :
    S ≤ ∑ k ∈ range N, mercTerm x k
        + 2 * (1 / (2 * (N : ℝ) + 1)) * x ^ (2 * N + 1) * (1 - x ^ 2)⁻¹ := by
  have htail : HasSum (fun k => mercTerm x (k + N)) (S - ∑ k ∈ range N, mercTerm x k) :=
    (hasSum_nat_add_iff' N).mpr hS
  have hx2 : x ^ 2 < 1 := by nlinarith
  set c : ℝ := 2 * (1 / (2 * (N : ℝ) + 1)) * x ^ (2 * N + 1) with hc
  have hgeom : HasSum (fun k : ℕ => c * (x ^ 2) ^ k) (c * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left c
  have hle : ∀ k, mercTerm x (k + N) ≤ c * (x ^ 2) ^ k := by
    intro k
    have h1 : (1 : ℝ) / (2 * ((k + N : ℕ) : ℝ) + 1) ≤ 1 / (2 * (N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hpow : (0 : ℝ) ≤ x ^ (2 * N + 1) * (x ^ 2) ^ k := by positivity
    calc mercTerm x (k + N)
        = 2 * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * (x ^ (2 * N + 1) * (x ^ 2) ^ k) := by
          unfold mercTerm; ring
      _ ≤ 2 * (1 / (2 * (N : ℝ) + 1)) * (x ^ (2 * N + 1) * (x ^ 2) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ hpow
          linarith
      _ = c * (x ^ 2) ^ k := by rw [hc]; ring
  have := hasSum_le hle htail hgeom
  linarith
theorem hasSum_log_two : HasSum (mercTerm (1 / 3)) (Real.log 2) := by
  have h := Real.hasSum_log_one_add_inv (a := (1 : ℝ)) one_pos
  convert h using 2 <;> norm_num [mercTerm]
theorem hasSum_log_three_halves : HasSum (mercTerm (1 / 5)) (Real.log 3 - Real.log 2) := by
  have h := Real.hasSum_log_one_add_inv (a := (2 : ℝ)) two_pos
  have h32 : Real.log 3 - Real.log 2 = Real.log (1 + (2 : ℝ)⁻¹) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [h32]
  convert h using 2; norm_num [mercTerm]
theorem ln2_lo_le_log_two : (ln2_lo : ℝ) ≤ Real.log 2 := by
  refine le_trans ?_ (partial_le_of_hasSum (by norm_num) hasSum_log_two 65)
  simp only [mercTerm, Finset.sum_range_succ, Finset.sum_range_zero, ln2_lo]
  norm_num
theorem log_two_le_ln2_hi : Real.log 2 ≤ (ln2_hi : ℝ) := by
  refine le_trans (hasSum_le_partial_add_tail (by norm_num) (by norm_num) hasSum_log_two 65) ?_
  simp only [mercTerm, Finset.sum_range_succ, Finset.sum_range_zero, ln2_hi]
  norm_num
theorem ln3_lo_le_log_three : (ln3_lo : ℝ) ≤ Real.log 3 := by
  have h2 := partial_le_of_hasSum (by norm_num) hasSum_log_two 65
  have h3 := partial_le_of_hasSum (by norm_num) hasSum_log_three_halves 65
  have : (ln3_lo : ℝ) ≤ ∑ k ∈ range 65, mercTerm (1 / 3) k + ∑ k ∈ range 65, mercTerm (1 / 5) k := by
    simp only [mercTerm, Finset.sum_range_succ, Finset.sum_range_zero, ln3_lo]
    norm_num
  linarith
theorem log_three_le_ln3_hi : Real.log 3 ≤ (ln3_hi : ℝ) := by
  have h2 := hasSum_le_partial_add_tail (by norm_num) (by norm_num) hasSum_log_two 65
  have h3 := hasSum_le_partial_add_tail (by norm_num) (by norm_num) hasSum_log_three_halves 65
  have : ∑ k ∈ range 65, mercTerm (1 / 3) k
        + 2 * (1 / (2 * ((65 : ℕ) : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * 65 + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹
      + (∑ k ∈ range 65, mercTerm (1 / 5) k
        + 2 * (1 / (2 * ((65 : ℕ) : ℝ) + 1)) * (1 / 5 : ℝ) ^ (2 * 65 + 1) * (1 - (1 / 5 : ℝ) ^ 2)⁻¹)
      ≤ (ln3_hi : ℝ) := by
    simp only [mercTerm, Finset.sum_range_succ, Finset.sum_range_zero, ln3_hi]
    norm_num
  linarith
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
theorem delta_lo_le_δ : (delta_lo : ℝ) ≤ δ := by
  rw [δ_def, le_div_iff₀ log_two_pos]
  have hq : (delta_lo : ℝ) * (ln2_hi : ℝ) ≤ (ln3_lo : ℝ) := by
    rw [← Rat.cast_mul, Rat.cast_le]; unfold delta_lo ln2_hi ln3_lo; norm_num
  have h0 : (0 : ℝ) ≤ (delta_lo : ℝ) := by unfold delta_lo; positivity
  calc (delta_lo : ℝ) * Real.log 2 ≤ (delta_lo : ℝ) * (ln2_hi : ℝ) :=
        mul_le_mul_of_nonneg_left log_two_le_ln2_hi h0
    _ ≤ (ln3_lo : ℝ) := hq
    _ ≤ Real.log 3 := ln3_lo_le_log_three
theorem δ_le_delta_hi : δ ≤ (delta_hi : ℝ) := by
  rw [δ_def, div_le_iff₀ log_two_pos]
  have hq : (ln3_hi : ℝ) ≤ (delta_hi : ℝ) * (ln2_lo : ℝ) := by
    rw [← Rat.cast_mul, Rat.cast_le]; unfold delta_hi ln2_lo ln3_hi; norm_num
  have h0 : (0 : ℝ) ≤ (delta_hi : ℝ) := by unfold delta_hi; positivity
  calc Real.log 3 ≤ (ln3_hi : ℝ) := log_three_le_ln3_hi
    _ ≤ (delta_hi : ℝ) * (ln2_lo : ℝ) := hq
    _ ≤ (delta_hi : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left ln2_lo_le_log_two h0
theorem one_lt_δ : 1 < δ := by
  have := delta_lo_le_δ
  have h : (1 : ℝ) < (delta_lo : ℝ) := by
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt]; unfold delta_lo; norm_num
  linarith
theorem δ_lt_two : δ < 2 := by
  have := δ_le_delta_hi
  have h : (delta_hi : ℝ) < (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, Rat.cast_lt]; unfold delta_hi; norm_num
  linarith
end LogBounds
end CollatzMCycles
end

-- Linear form in the logarithms of two and three (CollatzMCycles/CycleProduct.lean).
section
namespace CollatzMCycles
namespace CycleProduct
open Real Finset
noncomputable def eps (nm k : ℕ) : ℝ := (1 - (2 / 3 : ℝ) ^ k) / nm
theorem eps_pos {nm k : ℕ} (hpos : 0 < nm) (hk : 1 ≤ k) : 0 < eps nm k := by
  unfold eps
  have : (2 / 3 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have : (0 : ℝ) < nm := by exact_mod_cast hpos
  apply div_pos <;> linarith
theorem eps_lt {nm k : ℕ} (hpos : 0 < nm) : eps nm k < 1 / nm := by
  unfold eps
  have : (0 : ℝ) < (2 / 3 : ℝ) ^ k := by positivity
  have : (0 : ℝ) < nm := by exact_mod_cast hpos
  apply div_lt_div_of_pos_right _ this
  linarith
theorem block_identity {nm k a : ℕ} (hpos : 0 < nm) (hsplit : nm + 1 = 2 ^ k * a) :
    (3 : ℝ) ^ k * a - 1 = (3 / 2 : ℝ) ^ k * nm * (1 + eps nm k) := by
  have hnm : (nm : ℝ) ≠ 0 := by positivity
  have h : (nm : ℝ) + 1 = 2 ^ k * a := by exact_mod_cast hsplit
  have h1 : (3 / 2 : ℝ) ^ k * (2 / 3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : (3 / 2 : ℝ) ^ k * 2 ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
  symm
  calc (3 / 2 : ℝ) ^ k * nm * (1 + eps nm k)
      = (3 / 2 : ℝ) ^ k * (nm + 1) - (3 / 2 : ℝ) ^ k * (2 / 3 : ℝ) ^ k := by
        unfold eps; field_simp; ring
    _ = (3 / 2 : ℝ) ^ k * (2 ^ k * a) - 1 := by rw [h, h1]
    _ = 3 ^ k * a - 1 := by rw [← mul_assoc, h2]
theorem block_log_identity {nm nm' k l a : ℕ} (hpos : 0 < nm) (hpos' : 0 < nm')
    (hsplit : nm + 1 = 2 ^ k * a) (hpeak : 2 ^ l * nm' + 1 = 3 ^ k * a) :
    ((k : ℝ) + l) * Real.log 2 - k * Real.log 3
      = Real.log nm - Real.log nm' + Real.log (1 + eps nm k) := by
  have hR : (2 : ℝ) ^ l * nm' = (3 / 2 : ℝ) ^ k * nm * (1 + eps nm k) := by
    rw [← block_identity hpos hsplit]
    have : ((2 ^ l * nm' + 1 : ℕ) : ℝ) = ((3 ^ k * a : ℕ) : ℝ) := by rw [hpeak]
    push_cast at this
    linarith
  have hnm : (0 : ℝ) < nm := by exact_mod_cast hpos
  have hnm' : (0 : ℝ) < nm' := by exact_mod_cast hpos'
  have heps : (0 : ℝ) < 1 + eps nm k := by
    have : 0 ≤ eps nm k := by unfold eps; apply div_nonneg _ hnm.le; have := pow_le_one₀ (n := k) (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num); linarith
    linarith
  have hlog := congrArg Real.log hR
  rw [Real.log_mul (by positivity) hnm'.ne', Real.log_mul (by positivity) heps.ne',
    Real.log_mul (by positivity) hnm.ne', Real.log_pow, Real.log_pow,
    Real.log_div (by norm_num) (by norm_num)] at hlog
  linarith
variable {m : ℕ} [NeZero m]
theorem cycle_product (nmin k l a : Fin m → ℕ)
    (hk : ∀ j, 1 ≤ k j)
    (hpos : ∀ j, 0 < nmin j)
    (hsplit : ∀ j, nmin j + 1 = 2 ^ k j * a j)
    (hpeak : ∀ j, 2 ^ l j * nmin (j + 1) + 1 = 3 ^ k j * a j) :
    0 < (((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) * Real.log 2
          - ((∑ j, k j : ℕ) : ℝ) * Real.log 3 ∧
    (((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) * Real.log 2
          - ((∑ j, k j : ℕ) : ℝ) * Real.log 3 < ∑ j, 1 / (nmin j : ℝ) := by
  have hΛ : (((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) * Real.log 2
          - ((∑ j, k j : ℕ) : ℝ) * Real.log 3
        = ∑ j, Real.log (1 + eps (nmin j) (k j)) := by
    have hcyc : ∑ j : Fin m, Real.log (nmin (j + 1)) = ∑ j : Fin m, Real.log (nmin j) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun j => Real.log (nmin j))
    have hsum : ∑ j, (((k j : ℝ) + l j) * Real.log 2 - k j * Real.log 3)
        = ∑ j, (Real.log (nmin j) - Real.log (nmin (j + 1)) + Real.log (1 + eps (nmin j) (k j))) :=
      Finset.sum_congr rfl (fun j _ =>
        block_log_identity (hpos j) (hpos (j + 1)) (hsplit j) (hpeak j))
    have hsum' : ∑ j, (((k j : ℝ) + l j) * Real.log 2 - k j * Real.log 3)
        = ∑ j, Real.log (1 + eps (nmin j) (k j)) := by
      rw [hsum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcyc, sub_self, zero_add]
    rw [← hsum']
    push_cast
    simp only [Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hΛ]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  constructor
  · apply Finset.sum_pos _ hne
    intro j _
    apply Real.log_pos
    linarith [eps_pos (hpos j) (hk j)]
  · apply Finset.sum_lt_sum_of_nonempty hne
    intro j _
    have h1 := eps_pos (hpos j) (hk j)
    have h2 := eps_lt (nm := nmin j) (k := k j) (hpos j)
    have := Real.log_lt_sub_one_of_pos (x := 1 + eps (nmin j) (k j)) (by linarith) (by linarith)
    linarith
theorem cycle_product_delta (nmin k l a : Fin m → ℕ)
    (hk : ∀ j, 1 ≤ k j)
    (hpos : ∀ j, 0 < nmin j)
    (hsplit : ∀ j, nmin j + 1 = 2 ^ k j * a j)
    (hpeak : ∀ j, 2 ^ l j * nmin (j + 1) + 1 = 3 ^ k j * a j) :
    0 < (((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) - ((∑ j, k j : ℕ) : ℝ) * LogBounds.δ ∧
    (((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) - ((∑ j, k j : ℕ) : ℝ) * LogBounds.δ
        < (∑ j, 1 / (nmin j : ℝ)) / Real.log 2 := by
  obtain ⟨h1, h2⟩ := cycle_product nmin k l a hk hpos hsplit hpeak
  have hl2 := LogBounds.log_two_pos
  rw [LogBounds.δ_def]
  have key : (((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) - ((∑ j, k j : ℕ) : ℝ) * (Real.log 3 / Real.log 2)
      = ((((∑ j, k j : ℕ) : ℝ) + ((∑ j, l j : ℕ) : ℝ)) * Real.log 2
          - ((∑ j, k j : ℕ) : ℝ) * Real.log 3) / Real.log 2 := by
    field_simp
  rw [key]
  constructor
  · exact div_pos h1 hl2
  · exact div_lt_div_of_pos_right h2 hl2
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.two_pow_l_mul_nmin_succ_add_one
    (D : MCycleData m) (j : Fin m) :
    2 ^ D.l j * D.nmin (j + 1) + 1 = 3 ^ D.k j * D.a j := by
  have h1 := D.two_pow_l_mul_nmin_succ j
  have h2 := D.peak_add_one j
  omega
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.cycle_product (D : MCycleData m) :
    0 < ((D.K : ℝ) + D.L) * Real.log 2 - D.K * Real.log 3 ∧
    ((D.K : ℝ) + D.L) * Real.log 2 - D.K * Real.log 3 < ∑ j, 1 / (D.nmin j : ℝ) :=
  CycleProduct.cycle_product D.nmin D.k D.l D.a D.k_pos D.nmin_pos D.nmin_add_one
    D.two_pow_l_mul_nmin_succ_add_one
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.cycle_product_delta (D : MCycleData m) :
    0 < ((D.K : ℝ) + D.L) - D.K * LogBounds.δ ∧
    ((D.K : ℝ) + D.L) - D.K * LogBounds.δ < (∑ j, 1 / (D.nmin j : ℝ)) / Real.log 2 :=
  CycleProduct.cycle_product_delta D.nmin D.k D.l D.a D.k_pos D.nmin_pos D.nmin_add_one
    D.two_pow_l_mul_nmin_succ_add_one
end CycleProduct
end CollatzMCycles
end

-- Lower bounds on the local minima from odd counts (CollatzMCycles/Telescopic.lean).
section
namespace CollatzMCycles
namespace Telescopic
open Real Finset LogBounds
variable {m : ℕ} [NeZero m]
theorem ofNat_succ (u : ℕ) : Fin.ofNat m (u + 1) = Fin.ofNat m u + 1 := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod]
theorem ofNat_add_ofNat (u v : ℕ) : Fin.ofNat m u + Fin.ofNat m v = Fin.ofNat m (u + v) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod]
noncomputable def x (nmin : Fin m → ℕ) (j : Fin m) : ℝ := Real.logb 2 ((nmin j : ℝ) + 1)
omit [NeZero m] in
theorem k_le_x (nmin k a : Fin m → ℕ)
    (hsplit : ∀ j, nmin j + 1 = 2 ^ k j * a j) (j : Fin m) :
    (k j : ℝ) ≤ x nmin j := by
  unfold x
  have ha : 1 ≤ a j := by
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · have := hsplit j; rw [h] at this; omega
    · exact h
  have h2 : (2 : ℝ) ^ k j ≤ (nmin j : ℝ) + 1 := by
    have : 2 ^ k j ≤ nmin j + 1 := by rw [hsplit j]; exact Nat.le_mul_of_pos_right _ ha
    exact_mod_cast this
  calc (k j : ℝ) = Real.logb 2 ((2 : ℝ) ^ k j) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 ((nmin j : ℝ) + 1) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
theorem one_step (nmin k l a : Fin m → ℕ)
    (hsplit : ∀ j, nmin j + 1 = 2 ^ k j * a j)
    (hpeak : ∀ j, 2 ^ l j * nmin (j + 1) + 1 = 3 ^ k j * a j) (j : Fin m) :
    x nmin (j + 1) ≤ x nmin j + (δ - 1) * k j := by
  unfold x
  have hN : nmin (j + 1) + 1 ≤ 3 ^ k j * a j := by
    have h2l : 1 ≤ 2 ^ l j := Nat.one_le_two_pow
    have := hpeak j
    nlinarith [Nat.le_mul_of_pos_left (nmin (j + 1)) h2l]
  have hNR : (nmin (j + 1) : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ k j * ((nmin j : ℝ) + 1) := by
    have h3 : ((nmin (j + 1) + 1 : ℕ) : ℝ) ≤ ((3 ^ k j * a j : ℕ) : ℝ) := by exact_mod_cast hN
    have hs : ((nmin j : ℝ) + 1) = 2 ^ k j * a j := by exact_mod_cast hsplit j
    push_cast at h3
    rw [hs, ← mul_assoc, ← mul_pow]
    norm_num
    exact h3
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ k j * ((nmin j : ℝ) + 1) := by positivity
  calc Real.logb 2 ((nmin (j + 1) : ℝ) + 1)
      ≤ Real.logb 2 ((3 / 2 : ℝ) ^ k j * ((nmin j : ℝ) + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hNR
    _ = (k j : ℝ) * Real.logb 2 (3 / 2) + Real.logb 2 ((nmin j : ℝ) + 1) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
    _ = Real.logb 2 ((nmin j : ℝ) + 1) + (δ - 1) * k j := by
        rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
        unfold δ; ring
theorem telescopic (nmin k l a : Fin m → ℕ)
    (hsplit : ∀ j, nmin j + 1 = 2 ^ k j * a j)
    (hpeak : ∀ j, 2 ^ l j * nmin (j + 1) + 1 = 3 ^ k j * a j)
    (t : ℕ) (r : Fin m) :
    (∑ u ∈ range t, (k (r + Fin.ofNat m u) : ℝ)) ≤ (∑ u ∈ range t, δ ^ u) * x nmin r := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
    have hsplit_sum : (∑ u ∈ range (t + 1), (k (r + Fin.ofNat m u) : ℝ))
        = (k r : ℝ) + ∑ u ∈ range t, (k ((r + 1) + Fin.ofNat m u) : ℝ) := by
      rw [Finset.sum_range_succ', Fin.ofNat_zero, add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [ofNat_succ]
      congr 2
      abel
    have hgeom : (∑ u ∈ range (t + 1), δ ^ u) = 1 + δ * ∑ u ∈ range t, δ ^ u := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      ring
    have hG : 0 ≤ ∑ u ∈ range t, δ ^ u :=
      Finset.sum_nonneg (fun u _ => pow_nonneg (by linarith [one_lt_δ]) u)
    have hδ := one_lt_δ
    have hkx := k_le_x nmin k a hsplit r
    have hstep := one_step nmin k l a hsplit hpeak r
    have hih := ih (r + 1)
    rw [hsplit_sum, hgeom]
    have hc : 0 ≤ 1 + (δ - 1) * ∑ u ∈ range t, δ ^ u := by
      have : 0 ≤ (δ - 1) * ∑ u ∈ range t, δ ^ u := mul_nonneg (by linarith) hG
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hstep hG, mul_le_mul_of_nonneg_left hkx hc]
theorem geom_sum_δ (t : ℕ) : (∑ u ∈ range t, δ ^ u) = (δ ^ t - 1) / (δ - 1) :=
  geom_sum_eq (ne_of_gt one_lt_δ) t
theorem δ_pow_sub_one_pos {t : ℕ} (ht : 1 ≤ t) : 0 < δ ^ t - 1 := by
  have := one_lt_pow₀ one_lt_δ (by omega : t ≠ 0)
  linarith
theorem closed_form (nmin k l a : Fin m → ℕ)
    (hsplit : ∀ j, nmin j + 1 = 2 ^ k j * a j)
    (hpeak : ∀ j, 2 ^ l j * nmin (j + 1) + 1 = 3 ^ k j * a j)
    {t : ℕ} (ht : 1 ≤ t) (r : Fin m) :
    (δ - 1) * (∑ u ∈ range t, (k (r + Fin.ofNat m u) : ℝ)) / (δ ^ t - 1) ≤ x nmin r := by
  have h := telescopic nmin k l a hsplit hpeak t r
  rw [geom_sum_δ] at h
  have hδ : 0 < δ - 1 := by linarith [one_lt_δ]
  have hp := δ_pow_sub_one_pos ht
  rw [div_le_iff₀ hp]
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ] at h
  linarith
noncomputable def _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.x2 (D : MCycleData m) (j : Fin m) : ℝ :=
  Real.logb 2 ((D.nmin j : ℝ) + 1)
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.x2_eq (D : MCycleData m) : D.x2 = x D.nmin := rfl
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.k_le_x2 (D : MCycleData m) (j : Fin m) :
    (D.k j : ℝ) ≤ D.x2 j :=
  Telescopic.k_le_x D.nmin D.k D.a D.nmin_add_one j
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.x2_succ_le (D : MCycleData m) (j : Fin m) :
    D.x2 (j + 1) ≤ D.x2 j + (δ - 1) * D.k j :=
  Telescopic.one_step D.nmin D.k D.l D.a D.nmin_add_one D.two_pow_l_mul_nmin_succ_add_one j
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.telescopic (D : MCycleData m) (t : ℕ) (r : Fin m) :
    (∑ u ∈ range t, (D.k (r + Fin.ofNat m u) : ℝ)) ≤ (∑ u ∈ range t, δ ^ u) * D.x2 r :=
  Telescopic.telescopic D.nmin D.k D.l D.a D.nmin_add_one D.two_pow_l_mul_nmin_succ_add_one t r
theorem _root_.Collatz.P.S0020Aux.CollatzMCycles.MCycleData.closed_form (D : MCycleData m) {t : ℕ} (ht : 1 ≤ t)
    (r : Fin m) :
    (δ - 1) * (∑ u ∈ range t, (D.k (r + Fin.ofNat m u) : ℝ)) / (δ ^ t - 1)
      ≤ Real.logb 2 ((D.nmin r : ℝ) + 1) :=
  Telescopic.closed_form D.nmin D.k D.l D.a D.nmin_add_one D.two_pow_l_mul_nmin_succ_add_one ht r
end Telescopic
end CollatzMCycles
end

-- Continued-fraction gap bounds (CollatzMCycles/Unimodular.lean).
section
namespace CollatzMCycles
open LogBounds (δ)
def D : ℕ := 2 ^ 220
def deltaHiNum : ℕ := 2670656530554754882264608135970714174812783383528749517525579880920
def deltaLoNum : ℕ := 2670656530554754882264608135970714174812783383528749517525579880575
def ln2LoNum : ℕ := 1167950688773872517954935089893261764285717328480531383045641523482
theorem D_pos : 0 < D := by unfold D; positivity
theorem D_real_pos : (0 : ℝ) < D := by exact_mod_cast D_pos
theorem deltaHi_eq : (deltaHiNum : ℝ) / D = (LogBounds.delta_hi : ℝ) := by
  unfold LogBounds.delta_hi deltaHiNum D; push_cast; norm_num
theorem deltaLo_eq : (deltaLoNum : ℝ) / D = (LogBounds.delta_lo : ℝ) := by
  unfold LogBounds.delta_lo deltaLoNum D; push_cast; norm_num
theorem ln2Lo_eq : (ln2LoNum : ℝ) / D = (LogBounds.ln2_lo : ℝ) := by
  unfold LogBounds.ln2_lo ln2LoNum D; push_cast; norm_num
theorem deltaLo_le_δ : (deltaLoNum : ℝ) / D ≤ δ := deltaLo_eq ▸ LogBounds.delta_lo_le_δ
theorem δ_le_deltaHi : δ ≤ (deltaHiNum : ℝ) / D := deltaHi_eq ▸ LogBounds.δ_le_delta_hi
theorem ln2Lo_le_log_two : (ln2LoNum : ℝ) / D ≤ Real.log 2 :=
  ln2Lo_eq ▸ LogBounds.ln2_lo_le_log_two
theorem ln2Lo_pos : (0 : ℝ) < (ln2LoNum : ℝ) / D := by
  have : (0 : ℝ) < ln2LoNum := by exact_mod_cast (by unfold ln2LoNum; norm_num : 0 < ln2LoNum)
  exact div_pos this D_real_pos
theorem one_lt_deltaLo : (1 : ℝ) < (deltaLoNum : ℝ) / D := by
  rw [lt_div_iff₀ D_real_pos, one_mul]
  exact_mod_cast (by unfold D deltaLoNum; norm_num : D < deltaLoNum)
theorem unimodular_sl2z_quadrant_exclusion
    (q_pos q_neg rem_pos rem_neg u v K drift : Int)
    (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hrem_pos : 0 < rem_pos) (hrem_neg : rem_neg ≤ 0)
    (hK : K = u * q_pos + v * q_neg)
    (hdrift : drift = u * rem_pos + v * rem_neg)
    (hK_pos : 1 ≤ K)
    (hdrift_pos : 0 < drift)
    (hdrift_lt : drift < rem_pos) :
    q_pos + q_neg ≤ K := by
  by_cases hu : u ≤ 0
  · by_cases hv : v ≤ 0
    · have h1 : u * q_pos ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hu (Int.le_of_lt hq_pos)
      have h2 : v * q_neg ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hv (Int.le_of_lt hq_neg)
      omega
    · have hv_pos : 0 ≤ v := by omega
      have h1 : u * rem_pos ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hu (Int.le_of_lt hrem_pos)
      have h2 : v * rem_neg ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hv_pos hrem_neg
      omega
  · have hu1 : 1 ≤ u := by omega
    by_cases hv : v ≤ 0
    · have h1 : rem_pos ≤ u * rem_pos := by
        have h_sub : 0 ≤ (u - 1) * rem_pos :=
          Int.mul_nonneg (by omega) (Int.le_of_lt hrem_pos)
        have h_id : u * rem_pos = rem_pos + (u - 1) * rem_pos := by
          rw [Int.sub_mul, Int.one_mul]; omega
        omega
      have h2 : 0 ≤ v * rem_neg := Int.mul_nonneg_of_nonpos_of_nonpos hv hrem_neg
      omega
    · have hv1 : 1 ≤ v := by omega
      have h1 : q_pos ≤ u * q_pos := by
        have h_sub : 0 ≤ (u - 1) * q_pos :=
          Int.mul_nonneg (by omega) (Int.le_of_lt hq_pos)
        have h_id : u * q_pos = q_pos + (u - 1) * q_pos := by
          rw [Int.sub_mul, Int.one_mul]; omega
        omega
      have h2 : q_neg ≤ v * q_neg := by
        have h_sub : 0 ≤ (v - 1) * q_neg :=
          Int.mul_nonneg (by omega) (Int.le_of_lt hq_neg)
        have h_id : v * q_neg = q_neg + (v - 1) * q_neg := by
          rw [Int.sub_mul, Int.one_mul]; omega
        omega
      omega
theorem quadrant_exclusion_real
    (q_pos q_neg u v K : ℤ) (rem_pos rem_neg drift : ℝ)
    (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hrem_pos : 0 < rem_pos) (hrem_neg : rem_neg ≤ 0)
    (hK : K = u * q_pos + v * q_neg)
    (hdrift : drift = u * rem_pos + v * rem_neg)
    (hK_pos : 1 ≤ K)
    (hdrift_pos : 0 < drift)
    (hdrift_lt : drift < rem_pos) :
    q_pos + q_neg ≤ K := by
  by_cases hu : u ≤ 0
  · by_cases hv : v ≤ 0
    · have h1 : u * q_pos ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hu (Int.le_of_lt hq_pos)
      have h2 : v * q_neg ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hv (Int.le_of_lt hq_neg)
      omega
    · have hv_pos : (0 : ℝ) ≤ v := by exact_mod_cast (by omega : (0 : ℤ) ≤ v)
      have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu
      have h1 : (u : ℝ) * rem_pos ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu' hrem_pos.le
      have h2 : (v : ℝ) * rem_neg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv_pos hrem_neg
      linarith
  · have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : (1 : ℤ) ≤ u)
    by_cases hv : v ≤ 0
    · have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv
      have h1 : rem_pos ≤ u * rem_pos := by nlinarith
      have h2 : 0 ≤ (v : ℝ) * rem_neg := mul_nonneg_of_nonpos_of_nonpos hv' hrem_neg
      linarith
    · have hu1' : 1 ≤ u := by omega
      have hv1 : 1 ≤ v := by omega
      have h1 : q_pos ≤ u * q_pos := by nlinarith
      have h2 : q_neg ≤ v * q_neg := by nlinarith
      omega
theorem unimodular_exclusion
    (p_pos q_pos p_neg q_neg P K : ℤ) (δ d_lo : ℝ)
    (hdet : p_pos * q_neg - p_neg * q_pos = 1)
    (hq_pos : 0 < q_pos) (hq_neg : 0 < q_neg)
    (hd_lo : 0 < d_lo)
    (hpos : d_lo ≤ p_pos - q_pos * δ)
    (hneg : p_neg - q_neg * δ < 0)
    (hK : 1 ≤ K)
    (h0 : 0 < P - K * δ)
    (h1 : P - K * δ < d_lo) :
    q_pos + q_neg ≤ K := by
  set u : ℤ := q_neg * P - p_neg * K with hu
  set v : ℤ := -q_pos * P + p_pos * K with hv
  have hKuv : K = u * q_pos + v * q_neg := by
    rw [hu, hv]; linear_combination (-K) * hdet
  have hPuv : P = u * p_pos + v * p_neg := by
    rw [hu, hv]; linear_combination (-P) * hdet
  have hdrift : P - K * δ = u * (p_pos - q_pos * δ) + v * (p_neg - q_neg * δ) := by
    have hK' : (K : ℝ) = u * q_pos + v * q_neg := by exact_mod_cast hKuv
    have hP' : (P : ℝ) = u * p_pos + v * p_neg := by exact_mod_cast hPuv
    rw [hK', hP']; ring
  exact quadrant_exclusion_real q_pos q_neg u v K (p_pos - q_pos * δ) (p_neg - q_neg * δ)
    (P - K * δ) hq_pos hq_neg (lt_of_lt_of_le hd_lo hpos) hneg.le hKuv hdrift hK h0
    (lt_of_lt_of_le h1 hpos)
structure Record where
  p_pos : ℕ
  q_pos : ℕ
  p_neg : ℕ
  q_neg : ℕ
  deriving Repr, DecidableEq
namespace Record
def kNext (r : Record) : ℕ := r.q_pos + r.q_neg
def dLoNum (r : Record) : ℤ := (r.p_pos : ℤ) * D - r.q_pos * deltaHiNum
noncomputable def dLo (r : Record) : ℝ := (r.p_pos : ℝ) - r.q_pos * ((deltaHiNum : ℝ) / D)
def valid (r : Record) : Bool :=
  (r.p_pos : ℤ) * r.q_neg - r.p_neg * r.q_pos == 1 && 0 < r.q_pos && 0 < r.q_neg &&
    r.q_pos * deltaHiNum < r.p_pos * D && r.p_neg * D < r.q_neg * deltaLoNum
theorem dLo_eq (r : Record) : r.dLo = (r.dLoNum : ℝ) / D := by
  unfold dLo dLoNum
  have := D_pos
  push_cast
  field_simp
theorem valid_iff (r : Record) :
    r.valid = true ↔ ((r.p_pos : ℤ) * r.q_neg - r.p_neg * r.q_pos = 1 ∧ 0 < r.q_pos ∧
      0 < r.q_neg ∧ r.q_pos * deltaHiNum < r.p_pos * D ∧ r.p_neg * D < r.q_neg * deltaLoNum) := by
  unfold valid
  simp [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
theorem step (r : Record) (hr : r.valid = true)
    (P K : ℕ) (hK : 1 ≤ K)
    (h0 : 0 < (P : ℝ) - K * δ) (h1 : (P : ℝ) - K * δ < r.dLo) :
    r.kNext ≤ K := by
  obtain ⟨hdet, hqp, hqn, hdpos, hdneg⟩ := (valid_iff r).1 hr
  have hδlo := deltaLo_le_δ
  have hδhi := δ_le_deltaHi
  have hD : (0 : ℝ) < D := by exact_mod_cast D_pos
  have hdlo_pos : 0 < r.dLo := by
    unfold dLo
    have : (r.q_pos : ℝ) * deltaHiNum < r.p_pos * D := by exact_mod_cast hdpos
    rw [sub_pos, mul_div_assoc', div_lt_iff₀ hD]; linarith
  have hpos : r.dLo ≤ (r.p_pos : ℝ) - r.q_pos * δ := by
    unfold dLo
    have hq : (0 : ℝ) ≤ r.q_pos := by positivity
    nlinarith
  have hneg : (r.p_neg : ℝ) - r.q_neg * δ < 0 := by
    have h1 : (r.p_neg : ℝ) * D < r.q_neg * deltaLoNum := by exact_mod_cast hdneg
    have h2 : (r.p_neg : ℝ) < r.q_neg * ((deltaLoNum : ℝ) / D) := by
      rw [mul_div_assoc', lt_div_iff₀ hD]; linarith
    have hq : (0 : ℝ) ≤ r.q_neg := by positivity
    nlinarith
  have key := unimodular_exclusion r.p_pos r.q_pos r.p_neg r.q_neg P K δ r.dLo hdet
    (by exact_mod_cast hqp) (by exact_mod_cast hqn) hdlo_pos (by push_cast; exact hpos)
    (by push_cast; exact hneg) (by exact_mod_cast hK) (by push_cast; exact h0)
    (by push_cast; exact h1)
  unfold kNext
  exact_mod_cast key
end Record
end CollatzMCycles
end

-- Verification of the arithmetic certificate (CollatzMCycles/Witnesses.lean).
section
namespace CollatzMCycles
open Finset
open LogBounds (δ)
def Ktop : ℕ := 2438425051595107335801557824
def powHi : ℕ → ℕ
  | 0 => D
  | t + 1 => (powHi t * deltaHiNum + (D - 1)) / D
def sumHi : ℕ → ℕ
  | 0 => 0
  | t + 1 => sumHi t + powHi t
def gLoNum (t : ℕ) : ℕ := D * D / sumHi t
def kRem (t kStage m : ℕ) : ℕ := (t * kStage + m - 1) / m
def floorProd (e2 : ℤ) (e3 : ℕ) : ℕ :=
  if 0 ≤ e2 then 3 ^ e3 * 2 ^ e2.toNat else 3 ^ e3 / 2 ^ (-e2).toNat
def witM (e2 : ℤ) (e3 : ℕ) : ℕ := max ((704 * 2 ^ 60) + 2) (floorProd e2 e3 + 1)
def witOK (t kStage m : ℕ) (w : ℤ × ℕ) : Bool :=
  decide (floorProd w.1 w.2 + 1 ≤ (704 * 2 ^ 60) + 2) ||
    decide (w.1 * (D : ℤ) + (w.2 : ℤ) * (deltaHiNum : ℤ) < ((kRem t kStage m * gLoNum t : ℕ) : ℤ))
def witsOK (m kStage : ℕ) : ℕ → List (ℤ × ℕ) → Bool
  | _, [] => true
  | i, w :: ws => witOK (m - i) kStage m w && witsOK m kStage (i + 1) ws
def recipSum : List (ℤ × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | w :: ws =>
    let p := recipSum ws
    (p.1 * (witM w.1 w.2 - 1) + p.2, p.2 * (witM w.1 w.2 - 1))
structure StepCert where
  record : Record
  wits : List (ℤ × ℕ)
  deriving Repr
def StepCert.check (m kStage : ℕ) (c : StepCert) : Bool :=
  c.wits.length == m && c.record.valid && witsOK m kStage 0 c.wits &&
    decide (((recipSum c.wits).1 * D * D : ℤ) ≤ ((recipSum c.wits).2 * ln2LoNum : ℕ) * c.record.dLoNum)
def chainOK (m : ℕ) : ℕ → List StepCert → Bool
  | kcur, [] => decide (Ktop ≤ kcur)
  | kcur, c :: cs => c.check m kcur && chainOK m c.record.kNext cs
theorem ceilDiv_ge (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ (((a + (d - 1)) / d : ℕ) : ℝ) := by
  have h : a ≤ (a + (d - 1)) / d * d := by
    have h1 := Nat.div_add_mod (a + (d - 1)) d
    have h2 := Nat.mod_lt (a + (d - 1)) hd
    have h3 : a ≤ d * ((a + (d - 1)) / d) := by omega
    rwa [Nat.mul_comm] at h3
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  exact_mod_cast h
theorem powHi_ge (t : ℕ) : ((deltaHiNum : ℝ) / D) ^ t ≤ (powHi t : ℝ) / D := by
  induction t with
  | zero => simp [powHi, D_real_pos.ne']
  | succ t ih =>
    have hD := D_real_pos
    have h1 : ((deltaHiNum : ℝ) / D) ^ (t + 1) ≤ (powHi t : ℝ) / D * ((deltaHiNum : ℝ) / D) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    have h2 : (powHi t : ℝ) / D * ((deltaHiNum : ℝ) / D) =
        ((powHi t * deltaHiNum : ℕ) : ℝ) / D / D := by push_cast; ring
    have h3 : ((powHi t * deltaHiNum : ℕ) : ℝ) / D ≤
        (((powHi t * deltaHiNum + (D - 1)) / D : ℕ) : ℝ) := ceilDiv_ge _ _ D_pos
    calc ((deltaHiNum : ℝ) / D) ^ (t + 1) ≤ _ := h1
      _ = _ := h2
      _ ≤ (((powHi t * deltaHiNum + (D - 1)) / D : ℕ) : ℝ) / D :=
          div_le_div_of_nonneg_right h3 hD.le
      _ = (powHi (t + 1) : ℝ) / D := by rfl
theorem sumHi_ge (t : ℕ) : ∑ u ∈ range t, ((deltaHiNum : ℝ) / D) ^ u ≤ (sumHi t : ℝ) / D := by
  induction t with
  | zero => simp [sumHi]
  | succ t ih =>
    rw [sum_range_succ]
    have : (sumHi (t + 1) : ℝ) / D = (sumHi t : ℝ) / D + (powHi t : ℝ) / D := by
      simp only [sumHi]; push_cast; ring
    rw [this]
    exact add_le_add ih (powHi_ge t)
theorem geom_le_sumHi (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhi : δ ≤ (deltaHiNum : ℝ) / D) (t : ℕ) :
    ∑ u ∈ range t, δ ^ u ≤ (sumHi t : ℝ) / D :=
  le_trans (sum_le_sum fun u _ => pow_le_pow_left₀ hδ0 hδhi u) (sumHi_ge t)
theorem sumHi_pos (t : ℕ) (ht : 1 ≤ t) : 0 < sumHi t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction s with
  | zero => simp [sumHi, powHi, D_pos]
  | succ s ih => simp only [sumHi] at ih ⊢; omega
theorem gLo_le (δ : ℝ) (hδ1 : 1 < δ) (hδhi : δ ≤ (deltaHiNum : ℝ) / D) (t : ℕ) (ht : 1 ≤ t) :
    (gLoNum t : ℝ) / D ≤ (δ - 1) / (δ ^ t - 1) := by
  have hD := D_real_pos
  set G : ℝ := ∑ u ∈ range t, δ ^ u with hG
  have hGpos : 0 < G := by
    rw [hG]
    exact sum_pos (fun u _ => pow_pos (by linarith) u) (nonempty_range_iff.2 (by omega))
  have hgeom : G * (δ - 1) = δ ^ t - 1 := geom_sum_mul δ t
  have hδt : 0 < δ ^ t - 1 := by rw [← hgeom]; exact mul_pos hGpos (by linarith)
  have hS : (0 : ℝ) < sumHi t := by exact_mod_cast sumHi_pos t ht
  have hGS : G ≤ (sumHi t : ℝ) / D := geom_le_sumHi δ (by linarith) hδhi t
  have hNat : gLoNum t * sumHi t ≤ D * D := Nat.div_mul_le_self (D * D) (sumHi t)
  have hNat' : (gLoNum t : ℝ) * sumHi t ≤ (D : ℝ) * D := by exact_mod_cast hNat
  have hkey : (gLoNum t : ℝ) / D * G ≤ 1 := by
    calc (gLoNum t : ℝ) / D * G ≤ (gLoNum t : ℝ) / D * ((sumHi t : ℝ) / D) :=
          mul_le_mul_of_nonneg_left hGS (by positivity)
      _ = (gLoNum t : ℝ) * sumHi t / (D * D) := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hNat'
  have : (δ - 1) / (δ ^ t - 1) = 1 / G := by
    rw [← hgeom]; field_simp
  rw [this, le_div_iff₀ hGpos]
  exact hkey
theorem kRem_le (t kStage m K S : ℕ) (hm : 1 ≤ m) (hK : kStage ≤ K) (hS : t * K ≤ m * S) :
    kRem t kStage m ≤ S := by
  unfold kRem
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : t * kStage ≤ t * K := Nat.mul_le_mul_left t hK
  omega
theorem floorProd_le (e2 : ℤ) (e3 : ℕ) :
    (floorProd e2 e3 : ℝ) ≤ (2 : ℝ) ^ e2 * (3 : ℝ) ^ e3 := by
  unfold floorProd
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    subst hk
    simp only [Int.toNat_natCast, zpow_natCast]
    push_cast; ring_nf; exact le_refl _
  · have hneg : e2 < 0 := lt_of_not_ge h
    set k := (-e2).toNat with hkdef
    have hk : (k : ℤ) = -e2 := Int.toNat_of_nonneg (by omega)
    have he2 : e2 = -(k : ℤ) := by omega
    rw [he2, zpow_neg, zpow_natCast]
    calc ((3 ^ e3 / 2 ^ k : ℕ) : ℝ) ≤ ((3 ^ e3 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := Nat.cast_div_le
      _ = ((2 : ℝ) ^ k)⁻¹ * 3 ^ e3 := by push_cast; ring
theorem witness_lower_bound (m t kStage K S n : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t) (hn : (704 * 2 ^ 60) < n) (hK : kStage ≤ K)
    (hS : t * K ≤ m * S)
    (htel : (δ - 1) * S / (δ ^ t - 1) ≤ Real.logb 2 ((n : ℝ) + 1))
    (w : ℤ × ℕ) (hw : witOK t kStage m w = true) : witM w.1 w.2 ≤ n + 1 := by
  have hD := D_real_pos
  have hδhi := δ_le_deltaHi
  have hδ1 : 1 < δ := LogBounds.one_lt_δ
  unfold witOK at hw
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
  unfold witM
  rcases hw with hw | hw
  · exact max_le (by omega) (by omega)
  · refine max_le (by omega) ?_
    have hkr : kRem t kStage m ≤ S := kRem_le t kStage m K S hm hK hS
    have hg : (gLoNum t : ℝ) / D ≤ (δ - 1) / (δ ^ t - 1) := gLo_le δ hδ1 hδhi t ht
    have hδt : 0 < δ ^ t - 1 := by
      have : (1 : ℝ) < δ ^ t := one_lt_pow₀ hδ1 (by omega)
      linarith
    have hV : (kRem t kStage m : ℝ) * ((gLoNum t : ℝ) / D) ≤ Real.logb 2 ((n : ℝ) + 1) := by
      calc (kRem t kStage m : ℝ) * ((gLoNum t : ℝ) / D)
          ≤ (S : ℝ) * ((δ - 1) / (δ ^ t - 1)) := by
            apply mul_le_mul (by exact_mod_cast hkr) hg (by positivity) (by positivity)
        _ = (δ - 1) * S / (δ ^ t - 1) := by ring
        _ ≤ _ := htel
    have hw' : (w.1 : ℝ) * D + (w.2 : ℝ) * deltaHiNum < (kRem t kStage m : ℝ) * gLoNum t := by
      have := hw
      push_cast at this ⊢
      exact_mod_cast this
    have hexp : (w.1 : ℝ) + w.2 * δ < Real.logb 2 ((n : ℝ) + 1) := by
      have h1 : (w.1 : ℝ) + w.2 * ((deltaHiNum : ℝ) / D) <
          (kRem t kStage m : ℝ) * ((gLoNum t : ℝ) / D) := by
        have := div_lt_div_of_pos_right hw' hD
        calc (w.1 : ℝ) + w.2 * ((deltaHiNum : ℝ) / D)
            = ((w.1 : ℝ) * D + (w.2 : ℝ) * deltaHiNum) / D := by
              field_simp
          _ < (kRem t kStage m : ℝ) * gLoNum t / D := this
          _ = (kRem t kStage m : ℝ) * ((gLoNum t : ℝ) / D) := by ring
      have h2 : (w.1 : ℝ) + w.2 * δ ≤ (w.1 : ℝ) + w.2 * ((deltaHiNum : ℝ) / D) := by
        have : (0 : ℝ) ≤ w.2 := by positivity
        nlinarith
      linarith
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow : (2 : ℝ) ^ ((w.1 : ℝ) + w.2 * δ) < (n : ℝ) + 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hn1] at this
    have hδ3 : (2 : ℝ) ^ δ = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    have hsplit : (2 : ℝ) ^ ((w.1 : ℝ) + w.2 * δ) = (2 : ℝ) ^ w.1 * (3 : ℝ) ^ w.2 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast, mul_comm (w.2 : ℝ) δ,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hδ3]
    have hfp : (floorProd w.1 w.2 : ℝ) < (n : ℝ) + 1 :=
      lt_of_le_of_lt (floorProd_le w.1 w.2) (hsplit ▸ hpow)
    have : floorProd w.1 w.2 < n + 1 := by exact_mod_cast hfp
    omega
theorem witsOK_sound (m kStage : ℕ) : ∀ (i0 : ℕ) (ws : List (ℤ × ℕ)),
    witsOK m kStage i0 ws = true →
    ∀ j < ws.length, witOK (m - (i0 + j)) kStage m (ws.getD j (0, 0)) = true
  | _, [], _, j, hj => absurd hj (by simp)
  | i0, w :: ws, h, j, hj => by
    simp only [witsOK, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := witsOK_sound m kStage (i0 + 1) ws h.2 j (by simpa using hj)
      rw [show i0 + (j + 1) = i0 + 1 + j by omega]
      simpa using this
theorem witM_ge (e2 : ℤ) (e3 : ℕ) : (704 * 2 ^ 60) + 2 ≤ witM e2 e3 := le_max_left _ _
theorem recipSum_den_pos : ∀ ws : List (ℤ × ℕ), 0 < (recipSum ws).2
  | [] => by simp [recipSum]
  | w :: ws => by
    simp only [recipSum]
    exact Nat.mul_pos (recipSum_den_pos ws) (by have := witM_ge w.1 w.2; omega)
theorem recipSum_bound (n : ℕ → ℕ) : ∀ (i0 : ℕ) (ws : List (ℤ × ℕ)),
    (∀ j < ws.length, witM (ws.getD j (0, 0)).1 (ws.getD j (0, 0)).2 ≤ n (i0 + j) + 1) →
    ∑ j ∈ range ws.length, 1 / (n (i0 + j) : ℝ) ≤ ((recipSum ws).1 : ℝ) / (recipSum ws).2
  | _, [], _ => by simp [recipSum]
  | i0, w :: ws, h => by
    have ih := recipSum_bound n (i0 + 1) ws (fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rw [show i0 + 1 + j = i0 + (j + 1) by omega]
      simpa using this)
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    simp only [List.length_cons, recipSum]
    set x := witM w.1 w.2 - 1 with hx
    have hxpos : 0 < x := by have := witM_ge w.1 w.2; omega
    have hn0 : (x : ℝ) ≤ n i0 := by exact_mod_cast (by omega : x ≤ n i0)
    have hden := recipSum_den_pos ws
    rw [sum_range_succ']
    simp only [add_zero]
    have h1 : 1 / (n i0 : ℝ) ≤ 1 / (x : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hxpos) hn0
    have hsum : ∑ j ∈ range ws.length, 1 / (n (i0 + (j + 1)) : ℝ) =
        ∑ j ∈ range ws.length, 1 / (n (i0 + 1 + j) : ℝ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show i0 + (j + 1) = i0 + 1 + j by omega]
    rw [hsum]
    have hd : (0 : ℝ) < (recipSum ws).2 := by exact_mod_cast hden
    have hx' : (0 : ℝ) < x := by exact_mod_cast hxpos
    have heq : ((((recipSum ws).1 * x + (recipSum ws).2 : ℕ)) : ℝ) / (((recipSum ws).2 * x : ℕ) : ℝ)
        = ((recipSum ws).1 : ℝ) / (recipSum ws).2 + 1 / x := by
      push_cast; field_simp
    rw [heq]
    linarith
theorem step_sound_aux (m kStage : ℕ) (hm : 1 ≤ m) (c : StepCert) (hc : c.check m kStage = true)
    (K L : ℕ) (hK : kStage ≤ K) (hK1 : 1 ≤ K)
    (n S : ℕ → ℕ)
    (hn : ∀ j < m, (704 * 2 ^ 60) < n j)
    (hS : ∀ j < m, (m - j) * K ≤ m * S j)
    (htel : ∀ j < m, (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((n j : ℝ) + 1))
    (h0 : 0 < ((K + L : ℕ) : ℝ) - K * δ)
    (h1 : ((K + L : ℕ) : ℝ) - K * δ < (∑ j ∈ range m, 1 / (n j : ℝ)) / Real.log 2) :
    c.record.kNext ≤ K := by
  unfold StepCert.check at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hlen, hvalid⟩, hwits⟩, hbudget⟩ := hc
  have hw := witsOK_sound m kStage 0 c.wits hwits
  have hM : ∀ j < c.wits.length,
      witM (c.wits.getD j (0, 0)).1 (c.wits.getD j (0, 0)).2 ≤ n (0 + j) + 1 := by
    intro j hj
    rw [zero_add]
    have hjm : j < m := hlen ▸ hj
    exact witness_lower_bound m (m - j) kStage K (S j) (n j) hm (by omega) (hn j hjm) hK
      (hS j hjm) (htel j hjm) _ (by simpa using hw j hj)
  have hsum := recipSum_bound n 0 c.wits hM
  simp only [zero_add, hlen] at hsum
  have hden : (0 : ℝ) < (recipSum c.wits).2 := by exact_mod_cast recipSum_den_pos c.wits
  have hD := D_real_pos
  have hl2 := ln2Lo_pos
  have hlog2 := ln2Lo_le_log_two
  have hbudgetR : ((recipSum c.wits).1 : ℝ) / (recipSum c.wits).2 ≤
      ((ln2LoNum : ℝ) / D) * c.record.dLo := by
    rw [Record.dLo_eq]
    have hb : ((recipSum c.wits).1 : ℝ) * D * D ≤
        ((recipSum c.wits).2 : ℝ) * ln2LoNum * c.record.dLoNum := by
      have := hbudget; push_cast at this ⊢; exact_mod_cast this
    rw [div_le_iff₀ hden]
    have : ((ln2LoNum : ℝ) / D) * ((c.record.dLoNum : ℝ) / D) * (recipSum c.wits).2 =
        ((recipSum c.wits).2 * ln2LoNum * c.record.dLoNum) / (D * D) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hlogpos := LogBounds.log_two_pos
  have hchain : (∑ j ∈ range m, 1 / (n j : ℝ)) / Real.log 2 ≤ c.record.dLo := by
    calc (∑ j ∈ range m, 1 / (n j : ℝ)) / Real.log 2
        ≤ (((recipSum c.wits).1 : ℝ) / (recipSum c.wits).2) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum hlogpos.le
      _ ≤ (((recipSum c.wits).1 : ℝ) / (recipSum c.wits).2) / ((ln2LoNum : ℝ) / D) :=
          div_le_div_of_nonneg_left (by positivity) hl2 hlog2
      _ ≤ c.record.dLo := by rw [div_le_iff₀ hl2, mul_comm]; exact hbudgetR
  exact Record.step c.record hvalid (K + L) K hK1 h0 (lt_of_lt_of_le h1 hchain)
theorem chain_sound_aux (m : ℕ) (hm : 1 ≤ m) (K L : ℕ) (hK1 : 1 ≤ K) (n S : ℕ → ℕ)
    (hn : ∀ j < m, (704 * 2 ^ 60) < n j)
    (hS : ∀ j < m, (m - j) * K ≤ m * S j)
    (htel : ∀ j < m, (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((n j : ℝ) + 1))
    (h0 : 0 < ((K + L : ℕ) : ℝ) - K * δ)
    (h1 : ((K + L : ℕ) : ℝ) - K * δ < (∑ j ∈ range m, 1 / (n j : ℝ)) / Real.log 2) :
    ∀ (kcur : ℕ) (certs : List StepCert), chainOK m kcur certs = true → kcur ≤ K → Ktop ≤ K
  | kcur, [], h, hK => by simp only [chainOK, decide_eq_true_eq] at h; omega
  | kcur, c :: cs, h, hK => by
    simp only [chainOK, Bool.and_eq_true] at h
    have hnext := step_sound_aux m kcur hm c h.1 K L hK hK1 n S hn hS htel h0 h1
    exact chain_sound_aux m hm K L hK1 n S hn hS htel h0 h1 c.record.kNext cs h.2 hnext
theorem chain_bound {m : ℕ} (hm : 1 ≤ m) (certs : List StepCert)
    (hchain : chainOK m 1 certs = true)
    (K L : ℕ) (hK1 : 1 ≤ K) (nmin S : Fin m → ℕ)
    (hn : ∀ j, (704 * 2 ^ 60) < nmin j)
    (hS : ∀ j : Fin m, (m - j) * K ≤ m * S j)
    (htel : ∀ j : Fin m, (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((nmin j : ℝ) + 1))
    (h0 : 0 < ((K + L : ℕ) : ℝ) - K * δ)
    (h1 : ((K + L : ℕ) : ℝ) - K * δ < (∑ j, 1 / (nmin j : ℝ)) / Real.log 2) : Ktop ≤ K := by
  classical
  let n' : ℕ → ℕ := fun j => if h : j < m then nmin ⟨j, h⟩ else 0
  let S' : ℕ → ℕ := fun j => if h : j < m then S ⟨j, h⟩ else 0
  have hn' : ∀ j (h : j < m), n' j = nmin ⟨j, h⟩ := fun j h => by simp [n', h]
  have hS' : ∀ j (h : j < m), S' j = S ⟨j, h⟩ := fun j h => by simp [S', h]
  have hsum : ∑ j, 1 / (nmin j : ℝ) = ∑ j ∈ range m, 1 / (n' j : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => 1 / (n' j : ℝ)) m]
    refine sum_congr rfl fun j _ => ?_
    rw [hn' j j.isLt]
  rw [hsum] at h1
  exact chain_sound_aux m hm K L hK1 n' S'
    (fun j hj => by rw [hn' j hj]; exact hn _)
    (fun j hj => by rw [hS' j hj]; exact hS ⟨j, hj⟩)
    (fun j hj => by rw [hS' j hj, hn' j hj]; exact htel ⟨j, hj⟩)
    h0 h1 1 certs hchain hK1
def chainToOK (m kTarget : ℕ) : ℕ → List StepCert → Bool
  | kcur, [] => decide (kTarget ≤ kcur)
  | kcur, c :: cs => c.check m kcur && chainToOK m kTarget c.record.kNext cs
theorem chainTo_sound_aux (m kTarget : ℕ) (hm : 1 ≤ m) (K L : ℕ) (hK1 : 1 ≤ K) (n S : ℕ → ℕ)
    (hn : ∀ j < m, (704 * 2 ^ 60) < n j)
    (hS : ∀ j < m, (m - j) * K ≤ m * S j)
    (htel : ∀ j < m, (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((n j : ℝ) + 1))
    (h0 : 0 < ((K + L : ℕ) : ℝ) - K * δ)
    (h1 : ((K + L : ℕ) : ℝ) - K * δ < (∑ j ∈ range m, 1 / (n j : ℝ)) / Real.log 2) :
    ∀ (kcur : ℕ) (certs : List StepCert), chainToOK m kTarget kcur certs = true → kcur ≤ K → kTarget ≤ K
  | kcur, [], h, hK => by simp only [chainToOK, decide_eq_true_eq] at h; omega
  | kcur, c :: cs, h, hK => by
    simp only [chainToOK, Bool.and_eq_true] at h
    have hnext := step_sound_aux m kcur hm c h.1 K L hK hK1 n S hn hS htel h0 h1
    exact chainTo_sound_aux m kTarget hm K L hK1 n S hn hS htel h0 h1 c.record.kNext cs h.2 hnext
theorem chainTo_bound {m : ℕ} (hm : 1 ≤ m) (kStart kTarget : ℕ) (certs : List StepCert)
    (hchain : chainToOK m kTarget kStart certs = true)
    (K L : ℕ) (hKstart : kStart ≤ K) (hK1 : 1 ≤ K) (nmin S : Fin m → ℕ)
    (hn : ∀ j, (704 * 2 ^ 60) < nmin j)
    (hS : ∀ j : Fin m, (m - j) * K ≤ m * S j)
    (htel : ∀ j : Fin m, (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((nmin j : ℝ) + 1))
    (h0 : 0 < ((K + L : ℕ) : ℝ) - K * δ)
    (h1 : ((K + L : ℕ) : ℝ) - K * δ < (∑ j, 1 / (nmin j : ℝ)) / Real.log 2) : kTarget ≤ K := by
  classical
  let n' : ℕ → ℕ := fun j => if h : j < m then nmin ⟨j, h⟩ else 0
  let S' : ℕ → ℕ := fun j => if h : j < m then S ⟨j, h⟩ else 0
  have hn' : ∀ j (h : j < m), n' j = nmin ⟨j, h⟩ := fun j h => by simp [n', h]
  have hS' : ∀ j (h : j < m), S' j = S ⟨j, h⟩ := fun j h => by simp [S', h]
  have hsum : ∑ j, 1 / (nmin j : ℝ) = ∑ j ∈ range m, 1 / (n' j : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => 1 / (n' j : ℝ)) m]
    refine sum_congr rfl fun j _ => ?_
    rw [hn' j j.isLt]
  rw [hsum] at h1
  exact chainTo_sound_aux m kTarget hm K L hK1 n' S'
    (fun j hj => by rw [hn' j hj]; exact hn _)
    (fun j hj => by rw [hS' j hj]; exact hS ⟨j, hj⟩)
    (fun j hj => by rw [hS' j hj, hn' j hj]; exact htel ⟨j, hj⟩)
    h0 h1 kStart certs hchain hKstart
def StepCert.checkPrefix (m kStage r : ℕ) (c : StepCert) : Bool :=
  c.wits.length == m && c.record.valid && witsOK m kStage r (c.wits.drop r) &&
    decide (((recipSum c.wits).1 * D * D : ℤ) ≤ ((recipSum c.wits).2 * ln2LoNum : ℕ) * c.record.dLoNum)
theorem step_with_prefix_bound {m : ℕ} (hm : 1 ≤ m) (kStage r : ℕ) (c : StepCert)
    (hc : c.checkPrefix m kStage r = true)
    (extB : ℕ → ℕ)
    (hext_ge : ∀ j < r, witM (c.wits.getD j (0, 0)).1 (c.wits.getD j (0, 0)).2 ≤ extB j)
    (K L : ℕ) (hK : kStage ≤ K) (hK1 : 1 ≤ K) (nmin S : Fin m → ℕ)
    (hext_nmin : ∀ j (hj : j < m), j < r → extB j ≤ nmin ⟨j, hj⟩ + 1)
    (hn : ∀ j, (704 * 2 ^ 60) < nmin j)
    (hS : ∀ j : Fin m, (m - j) * K ≤ m * S j)
    (htel : ∀ j : Fin m, (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((nmin j : ℝ) + 1))
    (h0 : 0 < ((K + L : ℕ) : ℝ) - K * δ)
    (h1 : ((K + L : ℕ) : ℝ) - K * δ < (∑ j, 1 / (nmin j : ℝ)) / Real.log 2) :
    c.record.kNext ≤ K := by
  classical
  let n' : ℕ → ℕ := fun j => if h : j < m then nmin ⟨j, h⟩ else 0
  have hn' : ∀ j (h : j < m), n' j = nmin ⟨j, h⟩ := fun j h => by simp [n', h]
  have hsum_eq : ∑ j, 1 / (nmin j : ℝ) = ∑ j ∈ range m, 1 / (n' j : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => 1 / (n' j : ℝ)) m]
    refine sum_congr rfl fun j _ => ?_
    rw [hn' j j.isLt]
  rw [hsum_eq] at h1
  unfold StepCert.checkPrefix at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hlen, hvalid⟩, hwits⟩, hbudget⟩ := hc
  have hw := witsOK_sound m kStage r (c.wits.drop r) hwits
  have hM : ∀ j < c.wits.length,
      witM (c.wits.getD j (0, 0)).1 (c.wits.getD j (0, 0)).2 ≤ n' (0 + j) + 1 := by
    intro j hj
    rw [zero_add]
    have hjm : j < m := hlen ▸ hj
    rw [hn' j hjm]
    by_cases hjr : j < r
    · exact le_trans (hext_ge j hjr) (hext_nmin j hjm hjr)
    · have hj_drop : j - r < (c.wits.drop r).length := by simp; omega
      have hwj := hw (j - r) hj_drop
      have hget : (c.wits.drop r).getD (j - r) (0, 0) = c.wits.getD j (0, 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le (Nat.not_lt.mp hjr)]
      rw [hget, Nat.add_sub_of_le (Nat.not_lt.mp hjr)] at hwj
      exact witness_lower_bound m (m - j) kStage K (S ⟨j, hjm⟩) (nmin ⟨j, hjm⟩) hm (by omega)
        (hn ⟨j, hjm⟩) hK (hS ⟨j, hjm⟩) (htel ⟨j, hjm⟩) _ hwj
  have hsum := recipSum_bound n' 0 c.wits hM
  simp only [zero_add, hlen] at hsum
  have hden : (0 : ℝ) < (recipSum c.wits).2 := by exact_mod_cast recipSum_den_pos c.wits
  have hD := D_real_pos
  have hl2 := ln2Lo_pos
  have hlog2 := ln2Lo_le_log_two
  have hbudgetR : ((recipSum c.wits).1 : ℝ) / (recipSum c.wits).2 ≤
      ((ln2LoNum : ℝ) / D) * c.record.dLo := by
    rw [Record.dLo_eq]
    have hb : ((recipSum c.wits).1 : ℝ) * D * D ≤
        ((recipSum c.wits).2 : ℝ) * ln2LoNum * c.record.dLoNum := by
      have := hbudget; push_cast at this ⊢; exact_mod_cast this
    rw [div_le_iff₀ hden]
    have : ((ln2LoNum : ℝ) / D) * ((c.record.dLoNum : ℝ) / D) * (recipSum c.wits).2 =
        ((recipSum c.wits).2 * ln2LoNum * c.record.dLoNum) / (D * D) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hlogpos := LogBounds.log_two_pos
  have hchain : (∑ j ∈ range m, 1 / (n' j : ℝ)) / Real.log 2 ≤ c.record.dLo := by
    calc (∑ j ∈ range m, 1 / (n' j : ℝ)) / Real.log 2
        ≤ (((recipSum c.wits).1 : ℝ) / (recipSum c.wits).2) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum hlogpos.le
      _ ≤ (((recipSum c.wits).1 : ℝ) / (recipSum c.wits).2) / ((ln2LoNum : ℝ) / D) :=
          div_le_div_of_nonneg_left (by positivity) hl2 hlog2
      _ ≤ c.record.dLo := by rw [div_le_iff₀ hl2, mul_comm]; exact hbudgetR
  exact Record.step c.record hvalid (K + L) K hK1 h0 (lt_of_lt_of_le h1 hchain)
theorem gLoNum_ge : ∀ m < 101, 1 ≤ m → 2 ^ 152 ≤ gLoNum m := by decide +kernel
theorem Ktop_ge : 2 ^ 68 ≤ Ktop := by unfold Ktop; norm_num
set_option maxRecDepth 10000 in
theorem terminal_sum_bound {m : ℕ} (hm : 1 ≤ m) (hm100 : m ≤ 100) (K : ℕ) (hK : Ktop ≤ K)
    (nmin : Fin m → ℕ) (hn : ∀ j, 0 < nmin j)
    (hfull : ∀ j, (δ - 1) * K / (δ ^ m - 1) ≤ Real.logb 2 ((nmin j : ℝ) + 1)) :
    ∑ j, 1 / (nmin j : ℝ) ≤ 100 * (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68) := by
  have hD := D_real_pos
  have hg : (gLoNum m : ℝ) / D ≤ (δ - 1) / (δ ^ m - 1) :=
    gLo_le δ LogBounds.one_lt_δ δ_le_deltaHi m hm
  have hg2 : (1 : ℝ) / 2 ^ 68 ≤ (gLoNum m : ℝ) / D := by
    have h := gLoNum_ge m (by omega) hm
    have h' : ((2 : ℝ) ^ 152) ≤ gLoNum m := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) hD]
    have : (D : ℝ) = 2 ^ 220 := by unfold D; push_cast; ring
    rw [this]
    nlinarith [h']
  set y : ℝ := (K : ℝ) / 2 ^ 68 with hy
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast le_trans Ktop_ge hK
  have hbound : ∀ j, 1 / (nmin j : ℝ) ≤ (2 : ℝ) ^ (1 - y) := by
    intro j
    have hx : y ≤ Real.logb 2 ((nmin j : ℝ) + 1) := by
      calc y = (K : ℝ) * (1 / 2 ^ 68) := by rw [hy]; ring
        _ ≤ (K : ℝ) * ((gLoNum m : ℝ) / D) := mul_le_mul_of_nonneg_left hg2 (by positivity)
        _ ≤ (K : ℝ) * ((δ - 1) / (δ ^ m - 1)) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = (δ - 1) * K / (δ ^ m - 1) := by ring
        _ ≤ _ := hfull j
    have hpos : (0 : ℝ) < (nmin j : ℝ) + 1 := by positivity
    have h2y : (2 : ℝ) ^ y ≤ (nmin j : ℝ) + 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at this
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ y := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hy1
      rwa [Real.rpow_one] at this
    have hnj : (2 : ℝ) ^ y / 2 ≤ nmin j := by linarith
    have hnpos : (0 : ℝ) < nmin j := by exact_mod_cast hn j
    calc 1 / (nmin j : ℝ) ≤ 1 / ((2 : ℝ) ^ y / 2) :=
          one_div_le_one_div_of_le (by positivity) hnj
      _ = (2 : ℝ) ^ (1 - y) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          field_simp
  calc ∑ j, 1 / (nmin j : ℝ) ≤ ∑ _j : Fin m, (2 : ℝ) ^ (1 - y) := sum_le_sum fun j _ => hbound j
    _ = m * (2 : ℝ) ^ (1 - y) := by simp
    _ ≤ 100 * (2 : ℝ) ^ (1 - y) := by
        have : (m : ℝ) ≤ 100 := by exact_mod_cast hm100
        exact mul_le_mul_of_nonneg_right this (by positivity)
end CollatzMCycles
end

-- Six-stage certificate for the required cutoff (CollatzMCycles/WitnessData.lean).
section
namespace CollatzMCycles.WitnessData
def allBlocks : List StepCert := [
  ⟨⟨630118245525664765, 397560349370386783, 6724555128221608268, 4242721909926539673⟩, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]⟩,
  ⟨⟨7354673373747273033, 4640282259296926456, 36143248623210700400, 22803850947114245497⟩, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (97, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0)]⟩,
  ⟨⟨43497921996957973433, 27444133206411171953, 79641170620168673833, 50247984153525417450⟩, [
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (95, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0)]⟩,
  ⟨⟨123139092617126647266, 77692117359936589403, 202780263237295321099, 127940101513462006853⟩, [
    (0, 0), (0, 0), (70, 0), (109, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0)]⟩,
  ⟨⟨24849512215556238269573, 15678296618531818732906, 12261796429850908150604, 7736332199829210068325⟩, [
    (75, 0), (118, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0)]⟩,
  ⟨⟨599362460113865624518687902158, 378155609259623725703103696043, 3456479965974452268626125476129, 2180796053156940756896192173706⟩, [
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0), (120, 0),
    (120, 0)]⟩
]
def chain (m : ℕ) : List StepCert :=
  allBlocks.map fun c => { c with wits := c.wits.drop (91 - m) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chains_ok : ∀ m < 92, 1 ≤ m → chainOK m 1 (chain m) = true := by decide +kernel
end CollatzMCycles.WitnessData
end

-- Denominator control for the padé construction (CollatzMCycles/Diophantine/Lcm.lean).
section
namespace CollatzMCycles.Diophantine
open Nat
abbrev D (n : ℕ) : ℕ := Nat.lcmUpto n
theorem D_pos (n : ℕ) : 0 < D n := Nat.lcmUpto_pos n
theorem D_ne_zero (n : ℕ) : D n ≠ 0 := Nat.lcmUpto_ne_zero n
theorem dvd_D {j n : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : j ∣ D n :=
  Finset.dvd_lcm (f := id) (by simp [h1, h2])
theorem prime_dvd_primorial {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) : p ∣ primorial n :=
  hp.dvd_primorial_iff.mpr hpn
theorem primorial_le_four_pow (n : ℕ) : primorial n ≤ 4 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (primorial_lt_four_pow n hn.ne').le
theorem D_dvd_primorial_mul (n m e : ℕ)
    (h : ∀ p, p.Prime → p ≤ n → Nat.log p n ≤ 1 + e * Nat.log p m) :
    D n ∣ primorial n * D m ^ e := by
  have hprim : primorial n ≠ 0 := (primorial_pos n).ne'
  have hDm : D m ^ e ≠ 0 := pow_ne_zero _ (D_ne_zero m)
  rw [← Nat.factorization_prime_le_iff_dvd (D_ne_zero n) (mul_ne_zero hprim hDm)]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul hprim hDm,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Nat.factorization_lcmUpto m hp,
    smul_eq_mul]
  by_cases hpn : p ≤ n
  · have h1 : 1 ≤ (primorial n).factorization p :=
      hp.factorization_pos_of_dvd hprim (prime_dvd_primorial hp hpn)
    have := h p hp hpn
    omega
  · rw [Nat.log_of_lt (not_le.mp hpn)]
    exact Nat.zero_le _
theorem log_le_half (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    Nat.log p n ≤ 1 + 1 * Nat.log p (n / 2) := by
  have hp1 := hp.one_lt
  have hn0 : n ≠ 0 := by omega
  have hlog : 0 < Nat.log p n := Nat.log_pos hp1 hpn
  obtain ⟨t, ht⟩ : ∃ t, Nat.log p n = t + 1 := ⟨Nat.log p n - 1, by omega⟩
  have hpow : p ^ (t + 1) ≤ n := ht ▸ Nat.pow_log_le_self p hn0
  have h2 : p ^ t ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc p ^ t * 2 ≤ p ^ t * p := by gcongr; exact hp.two_le
      _ = p ^ (t + 1) := by ring
      _ ≤ n := hpow
  have := Nat.le_log_of_pow_le hp1 h2
  omega
theorem log_le_sqrt (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    Nat.log p n ≤ 1 + 2 * Nat.log p (Nat.sqrt n) := by
  have hp1 := hp.one_lt
  have hn0 : n ≠ 0 := by omega
  set s := Nat.sqrt n with hs
  have hlt : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
  by_cases hps : p ≤ s
  · have h1 : s < p ^ (Nat.log p s + 1) := Nat.lt_pow_succ_log_self hp1 s
    have h2 : n < p ^ (2 * Nat.log p s + 2) := by
      calc n < (s + 1) ^ 2 := hlt
        _ ≤ (p ^ (Nat.log p s + 1)) ^ 2 := by gcongr; omega
        _ = p ^ (2 * Nat.log p s + 2) := by ring
    have := Nat.log_lt_of_lt_pow hn0 h2
    omega
  · push Not at hps
    have h2 : n < p ^ 2 := by
      calc n < (s + 1) ^ 2 := hlt
        _ ≤ p ^ 2 := by gcongr; omega
    have := Nat.log_lt_of_lt_pow hn0 h2
    omega
theorem D_le_sixteen_pow (n : ℕ) : D n ≤ 16 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [D, Nat.lcmUpto]
    have hdvd := D_dvd_primorial_mul n (n / 2) 1 (fun p hp hpn => log_le_half n p hp hpn)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (primorial_pos n).ne'
      (pow_ne_zero _ (D_ne_zero _)))) hdvd
    have hih : D (n / 2) ≤ 16 ^ (n / 2) := ih (n / 2) (by omega)
    have h16 : (16 : ℕ) ^ (n / 2) ≤ 4 ^ n := by
      calc (16 : ℕ) ^ (n / 2) = 4 ^ (2 * (n / 2)) := by rw [pow_mul]; norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc D n ≤ primorial n * D (n / 2) ^ 1 := hle
      _ ≤ 4 ^ n * 16 ^ (n / 2) := by rw [pow_one]; gcongr; exact primorial_le_four_pow n
      _ ≤ 4 ^ n * 4 ^ n := by gcongr
      _ = 16 ^ n := by rw [← mul_pow]; norm_num
theorem D_le_four_pow_mul (n : ℕ) : D n ≤ 4 ^ n * 256 ^ Nat.sqrt n := by
  have hdvd := D_dvd_primorial_mul n (Nat.sqrt n) 2 (fun p hp hpn => log_le_sqrt n p hp hpn)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (primorial_pos n).ne'
    (pow_ne_zero _ (D_ne_zero _)))) hdvd
  calc D n ≤ primorial n * D (Nat.sqrt n) ^ 2 := hle
    _ ≤ 4 ^ n * (16 ^ Nat.sqrt n) ^ 2 := by
        gcongr; exacts [primorial_le_four_pow n, D_le_sixteen_pow _]
    _ = 4 ^ n * 256 ^ Nat.sqrt n := by rw [← pow_mul, mul_comm (Nat.sqrt n) 2, pow_mul]; norm_num
theorem sqrt_two_mul_le (k : ℕ) : Nat.sqrt (2 * k) ≤ k / 16 + 9 := by
  have h : Nat.sqrt (2 * k) < k / 16 + 10 := by
    rw [Nat.sqrt_lt']
    have h := Nat.div_add_mod k 16
    have hm := Nat.mod_lt k (show 16 > 0 by norm_num)
    generalize k / 16 = q at *
    generalize k % 16 = r at *
    subst h
    have : 32 * q + 30 < (q + 10) ^ 2 := by
      have h6 : 0 ≤ ((q : ℤ) - 6) ^ 2 := sq_nonneg _
      have : (32 * q + 30 : ℤ) < ((q : ℤ) + 10) ^ 2 := by nlinarith
      exact_mod_cast this
    omega
  omega
theorem D_two_mul_le (k : ℕ) : D (2 * k) ≤ 2 ^ 72 * 32 ^ k := by
  calc D (2 * k) ≤ 4 ^ (2 * k) * 256 ^ Nat.sqrt (2 * k) := D_le_four_pow_mul _
    _ ≤ 4 ^ (2 * k) * 256 ^ (k / 16 + 9) := by gcongr; norm_num; exact sqrt_two_mul_le k
    _ = 16 ^ k * (2 ^ (8 * (k / 16)) * 2 ^ 72) := by
        rw [pow_add, pow_mul, pow_mul]; norm_num
    _ ≤ 16 ^ k * (2 ^ k * 2 ^ 72) := by
        have : 8 * (k / 16) ≤ k := by omega
        gcongr
    _ = 2 ^ 72 * 32 ^ k := by
        rw [show (32 : ℕ) ^ k = 16 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
end CollatzMCycles.Diophantine
end

-- Padé polynomial identities (CollatzMCycles/Diophantine/PadeAlgebra.lean).
section
namespace CollatzMCycles.Diophantine
open Polynomial Finset
noncomputable section
def N1 : ℤ[X] := (X - C 28) * (X - C 30) * (X - C 35) ^ 2 * (X - C 40) * (X - C 42)
def B1 : ℤ[X] :=
  (1 - C 15 * X) * (1 - C 14 * X) * (1 - C 12 * X) ^ 2 * (2 - C 21 * X) * (1 - C 10 * X)
theorem N1_comp_scale : N1.comp (C 420 * X) = C 864360000 * B1 := by
  apply Polynomial.funext
  intro r
  simp [N1, B1]
  ring
theorem N1_comp_refl : N1.comp (C 70 - X) = N1 := by
  apply Polynomial.funext
  intro r
  simp [N1]
  ring
theorem comp_refl_refl (f : ℤ[X]) : (f.comp (C 70 - X)).comp (C 70 - X) = f := by
  rw [comp_assoc]
  simp
def S (k : ℕ) : ℤ[X] := ∑ j ∈ range (2 * k + 1), (C 6 * X) ^ j
theorem S_mul : S k * (1 - C 6 * X) = 1 - (C 6 * X) ^ (2 * k + 1) := geom_sum_mul_neg _ _
def Uhat (k : ℕ) : ℤ[X] := (B1 ^ k * S k ^ (2 * k + 1)) %ₘ X ^ (2 * k + 1)
theorem Uhat_coeff_eq_zero {k n : ℕ} (hn : 2 * k < n) : (Uhat k).coeff n = 0 := by
  apply coeff_eq_zero_of_degree_lt
  calc (Uhat k).degree < (X ^ (2 * k + 1) : ℤ[X]).degree := degree_modByMonic_lt _ (monic_X_pow _)
    _ = (2 * k + 1 : ℕ) := degree_X_pow _
    _ ≤ n := by exact_mod_cast hn
theorem Uhat_natDegree_le (k : ℕ) : (Uhat k).natDegree ≤ 2 * k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn => Uhat_coeff_eq_zero hn
theorem X_pow_dvd_B1_sub (k : ℕ) :
    X ^ (2 * k + 1) ∣ B1 ^ k - Uhat k * (1 - C 6 * X) ^ (2 * k + 1) := by
  set m := 2 * k + 1
  set q := (B1 ^ k * S k ^ m) /ₘ X ^ m
  have hmod : Uhat k + X ^ m * q = B1 ^ k * S k ^ m := modByMonic_add_div _ (X ^ m)
  have hS : S k * (1 - C 6 * X) = 1 - (C 6 * X) ^ m := S_mul
  have key : B1 ^ k - Uhat k * (1 - C 6 * X) ^ m =
      B1 ^ k * (1 - (1 - (C 6 * X) ^ m) ^ m) + X ^ m * (q * (1 - C 6 * X) ^ m) := by
    rw [← hS, mul_pow]
    linear_combination (-(1 - C 6 * X) ^ m) * hmod
  rw [key]
  apply dvd_add
  · apply Dvd.dvd.mul_left
    have h1 : (1 : ℤ[X]) - (1 - (C 6 * X) ^ m) ∣ 1 ^ m - (1 - (C 6 * X) ^ m) ^ m :=
      sub_dvd_pow_sub_pow _ _ _
    rw [one_pow] at h1
    refine dvd_trans ?_ h1
    rw [sub_sub_cancel, mul_pow]
    exact Dvd.intro_left _ rfl
  · exact Dvd.intro _ rfl
def Ut (k : ℕ) : ℤ[X] := ∑ j ∈ range (2 * k + 1), C (420 ^ (2 * k - j) * (Uhat k).coeff j) * X ^ j
theorem Ut_coeff (k n : ℕ) :
    (Ut k).coeff n = if n ≤ 2 * k then 420 ^ (2 * k - n) * (Uhat k).coeff n else 0 := by
  simp only [Ut, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp
theorem Ut_coeff_of_le {k n : ℕ} (hn : n ≤ 2 * k) :
    (Ut k).coeff n = 420 ^ (2 * k - n) * (Uhat k).coeff n := by
  rw [Ut_coeff, ite_eq_left_iff.mpr fun h => absurd hn h]
theorem Ut_natDegree_le (k : ℕ) : (Ut k).natDegree ≤ 2 * k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [Ut_coeff, ite_eq_right_iff.mpr fun h => absurd h (by omega)]
theorem Ut_comp_scale (k : ℕ) : (Ut k).comp (C 420 * X) = C (420 ^ (2 * k)) * Uhat k := by
  ext n
  rw [comp_C_mul_X_coeff, coeff_C_mul, Ut_coeff]
  split_ifs with h
  · rw [mul_comm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · rw [Uhat_coeff_eq_zero (by omega), mul_zero, zero_mul]
theorem scale_const (k : ℕ) : (420 : ℤ) ^ (2 * k) * 70 ^ (2 * k + 1) = 70 * 864360000 ^ k := by
  rw [show (864360000 : ℤ) = 420 ^ 2 * 70 ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
  ring
theorem X_pow_dvd_main (k : ℕ) :
    X ^ (2 * k + 1) ∣ C 70 * N1 ^ k - Ut k * (C 70 - X) ^ (2 * k + 1) := by
  set m := 2 * k + 1
  set f := C 70 * N1 ^ k - Ut k * (C 70 - X) ^ m with hf
  have hcomp : f.comp (C 420 * X) =
      C (70 * 864360000 ^ k) * (B1 ^ k - Uhat k * (1 - C 6 * X) ^ m) := by
    have h70 : (C 70 - X : ℤ[X]).comp (C 420 * X) = C 70 * (1 - C 6 * X) := by
      simp only [sub_comp, C_comp, X_comp]
      rw [show (C 420 : ℤ[X]) = C 70 * C 6 by rw [← C_mul]; norm_num]
      ring
    rw [hf, sub_comp, mul_comp, mul_comp, pow_comp, pow_comp, C_comp, N1_comp_scale,
      Ut_comp_scale, h70, mul_pow, mul_pow, ← C_pow, ← C_pow]
    have hsc : (C 70 : ℤ[X]) * C (864360000 ^ k) = C (70 * 864360000 ^ k) := by rw [← C_mul]
    have : (C (420 ^ (2 * k)) : ℤ[X]) * C (70 ^ m) = C (70 * 864360000 ^ k) := by
      rw [← C_mul, scale_const]
    linear_combination (B1 ^ k) * hsc - (Uhat k * (1 - C 6 * X) ^ m) * this
  have hdvd := X_pow_dvd_B1_sub k
  rw [X_pow_dvd_iff] at hdvd ⊢
  intro d hd
  have h1 := congrArg (fun p => p.coeff d) hcomp
  rw [comp_C_mul_X_coeff, coeff_C_mul, hdvd d hd, mul_zero] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact h
  · exact absurd h (pow_ne_zero _ (by norm_num))
def Num (k : ℕ) : ℤ[X] :=
  C 70 * N1 ^ k - Ut k * (C 70 - X) ^ (2 * k + 1) - (Ut k).comp (C 70 - X) * X ^ (2 * k + 1)
theorem X_pow_dvd_Num (k : ℕ) : X ^ (2 * k + 1) ∣ Num k :=
  dvd_sub (X_pow_dvd_main k) (dvd_mul_left _ _)
theorem Num_comp_refl (k : ℕ) : (Num k).comp (C 70 - X) = Num k := by
  simp only [Num, sub_comp, mul_comp, pow_comp, C_comp, X_comp, N1_comp_refl, comp_refl_refl,
    sub_sub_cancel]
  ring
theorem seventy_sub_pow_dvd_Num (k : ℕ) : (C 70 - X) ^ (2 * k + 1) ∣ Num k := by
  rcases X_pow_dvd_Num k with ⟨q, hq⟩
  refine ⟨q.comp (C 70 - X), ?_⟩
  have h := congrArg (fun p => p.comp (C 70 - X)) hq
  rw [Num_comp_refl, mul_comp, pow_comp, X_comp] at h
  exact h
def dmon (k : ℕ) : ℤ[X] := (X * (X - C 70)) ^ (2 * k + 1)
theorem dmon_monic (k : ℕ) : (dmon k).Monic := (monic_X.mul (monic_X_sub_C 70)).pow _
theorem dmon_natDegree (k : ℕ) : (dmon k).natDegree = 2 * (2 * k + 1) := by
  rw [dmon, (monic_X.mul (monic_X_sub_C (70 : ℤ))).natDegree_pow, monic_X.natDegree_mul
    (monic_X_sub_C 70), natDegree_X, natDegree_X_sub_C]
  ring
theorem neg_dmon (k : ℕ) : -dmon k = (X * (C 70 - X)) ^ (2 * k + 1) := by
  rw [dmon, show (X * (C 70 - X) : ℤ[X]) = -(X * (X - C 70)) by ring, Odd.neg_pow ⟨k, rfl⟩]
theorem isCoprime_X_seventy : IsCoprime (X : ℚ[X]) (70 - X) :=
  ⟨C (1 / 70), C (1 / 70), by
    have h : C (1 / 70 : ℚ) * (70 : ℚ[X]) = 1 := by
      rw [show (70 : ℚ[X]) = C 70 by rfl, ← C_mul]; norm_num
    linear_combination h⟩
theorem mul_pow_dvd_of_dvd {m : ℕ} {p : ℚ[X]}
    (h1 : X ^ m ∣ p) (h2 : (70 - X) ^ m ∣ p) : (X * (70 - X)) ^ m ∣ p := by
  rw [mul_pow]
  exact (isCoprime_X_seventy.pow (m := m) (n := m)).mul_dvd h1 h2
theorem dmon_dvd_Num (k : ℕ) : dmon k ∣ Num k := by
  have hQ : (dmon k).map (Int.castRingHom ℚ) ∣ (Num k).map (Int.castRingHom ℚ) := by
    have h1 := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) (X_pow_dvd_Num k)
    have h2 := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) (seventy_sub_pow_dvd_Num k)
    have hC70 : Polynomial.map (Int.castRingHom ℚ) (C 70) = 70 := by simp
    simp only [coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub, hC70]
      at h1 h2
    have h3 := mul_pow_dvd_of_dvd h1 h2
    have h4 : -(dmon k).map (Int.castRingHom ℚ) = (X * (70 - X)) ^ (2 * k + 1) := by
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) (neg_dmon k)
      simpa using this
    rw [← neg_dvd, h4]
    exact h3
  have hmonic := dmon_monic k
  rw [← modByMonic_eq_zero_iff_dvd hmonic]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_modByMonic _ hmonic, Polynomial.map_zero,
    modByMonic_eq_zero_iff_dvd (hmonic.map _)]
  exact hQ
def Pt (k : ℕ) : ℤ[X] := -(Num k /ₘ dmon k)
theorem Num_eq (k : ℕ) : Num k = (X * (C 70 - X)) ^ (2 * k + 1) * Pt k := by
  have h := modByMonic_add_div (Num k) (dmon k)
  rw [(modByMonic_eq_zero_iff_dvd (dmon_monic k)).mpr (dmon_dvd_Num k), zero_add] at h
  rw [Pt, ← neg_dmon, neg_mul_neg, h]
theorem N1_natDegree_le : N1.natDegree ≤ 6 := by
  unfold N1
  compute_degree!
theorem Num_natDegree_le (k : ℕ) : (Num k).natDegree ≤ 6 * k + 1 := by
  unfold Num
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_pow_le).trans ?_
    have := N1_natDegree_le
    nlinarith
  · refine (natDegree_mul_le).trans ?_
    have h1 := Ut_natDegree_le k
    have h2 : ((C 70 - X : ℤ[X]) ^ (2 * k + 1)).natDegree ≤ 2 * k + 1 := by
      refine natDegree_pow_le.trans ?_
      have : (C 70 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      nlinarith
    omega
  · refine (natDegree_mul_le).trans ?_
    have h1 : ((Ut k).comp (C 70 - X)).natDegree ≤ 2 * k := by
      refine natDegree_comp_le.trans ?_
      have : (C 70 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      have := Ut_natDegree_le k
      nlinarith
    rw [natDegree_X_pow]
    omega
theorem Pt_natDegree_le (k : ℕ) : (Pt k).natDegree ≤ 2 * k - 1 := by
  rw [Pt, natDegree_neg, natDegree_divByMonic (Num k) (dmon_monic k), dmon_natDegree]
  have := Num_natDegree_le k
  omega
theorem Pt_coeff_eq_zero {k n : ℕ} (hn : 2 * k ≤ n) : (Pt k).coeff n = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hnum : (Num 0).natDegree < (dmon 0).natDegree := by
      rw [dmon_natDegree]
      have := Num_natDegree_le 0
      omega
    have hdiv : Num 0 /ₘ dmon 0 = 0 := divByMonic_eq_zero_iff (dmon_monic 0) |>.mpr
      (degree_lt_degree hnum)
    simp [Pt, hdiv]
  · apply coeff_eq_zero_of_natDegree_lt
    have := Pt_natDegree_le k
    omega
def tnorm (N : ℕ) (p : ℤ[X]) : ℚ :=
  ∑ i ∈ range N, |(p.coeff i : ℚ)| * (1 / 32 : ℚ) ^ i
theorem tnorm_nonneg (N : ℕ) (p : ℤ[X]) : 0 ≤ tnorm N p :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
theorem tnorm_mono {M N : ℕ} (h : M ≤ N) (p : ℤ[X]) : tnorm M p ≤ tnorm N p :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => mul_nonneg (abs_nonneg _) (by positivity)
theorem coeff_le_tnorm {N n : ℕ} (hn : n < N) (p : ℤ[X]) :
    |(p.coeff n : ℚ)| * (1 / 32 : ℚ) ^ n ≤ tnorm N p := by
  rw [tnorm]
  exact single_le_sum (f := fun i => |(p.coeff i : ℚ)| * (1 / 32 : ℚ) ^ i)
    (fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)) (mem_range.mpr hn)
theorem tnorm_add_le (N : ℕ) (p q : ℤ[X]) : tnorm N (p + q) ≤ tnorm N p + tnorm N q := by
  rw [tnorm, tnorm, tnorm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_add, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
theorem tnorm_sub_le (N : ℕ) (p q : ℤ[X]) : tnorm N (p - q) ≤ tnorm N p + tnorm N q := by
  rw [tnorm, tnorm, tnorm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_sub, Int.cast_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
theorem tnorm_C_mul (N : ℕ) (a : ℤ) (p : ℤ[X]) :
    tnorm N (C a * p) = |(a : ℚ)| * tnorm N p := by
  simp only [tnorm, mul_sum, coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
theorem tnorm_X_mul_le (N : ℕ) (p : ℤ[X]) :
    tnorm N (X * p) ≤ (1 / 32 : ℚ) * tnorm N p := by
  rcases N with _ | M
  · simp [tnorm]
  · rw [tnorm, sum_range_succ', coeff_X_mul_zero, Int.cast_zero, abs_zero, zero_mul, add_zero]
    have h1 : (∑ k ∈ range M, |((X * p).coeff (k + 1) : ℚ)| * (1 / 32 : ℚ) ^ (k + 1)) =
        (1 / 32 : ℚ) * tnorm M p := by
      rw [tnorm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [coeff_X_mul, pow_succ]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (tnorm_mono (Nat.le_succ M) p) (by positivity)
theorem tnorm_linear_mul_le (N : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℤ[X]) :
    tnorm N ((C a - C b * X) * p) ≤ ((a : ℚ) + (b : ℚ) / 32) * tnorm N p := by
  have heq : (C a - C b * X) * p = C a * p - C b * (X * p) := by ring
  rw [heq]
  have h1 := tnorm_sub_le N (C a * p) (C b * (X * p))
  have ha' : (0 : ℚ) ≤ a := by positivity
  have hb' : (0 : ℚ) ≤ b := by positivity
  rw [tnorm_C_mul, tnorm_C_mul, abs_of_nonneg ha', abs_of_nonneg hb'] at h1
  have h2 := mul_le_mul_of_nonneg_left (tnorm_X_mul_le N p) hb'
  linarith
theorem tnorm_linear_chain {N : ℕ} {a b : ℤ} {M : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {q p : ℤ[X]} (hq : tnorm N q ≤ M * tnorm N p) :
    tnorm N ((C a - C b * X) * q) ≤ (((a : ℚ) + (b : ℚ) / 32) * M) * tnorm N p := by
  have h1 := tnorm_linear_mul_le N ha hb q
  have h2 : 0 ≤ (a : ℚ) + (b : ℚ) / 32 := by
    have : (0 : ℚ) ≤ a := by positivity
    have : (0 : ℚ) ≤ b := by positivity
    linarith
  calc tnorm N ((C a - C b * X) * q) ≤ ((a : ℚ) + (b : ℚ) / 32) * tnorm N q := h1
    _ ≤ ((a : ℚ) + (b : ℚ) / 32) * (M * tnorm N p) := mul_le_mul_of_nonneg_left hq h2
    _ = (((a : ℚ) + (b : ℚ) / 32) * M) * tnorm N p := by ring
theorem tnorm_B1_mul_le (N : ℕ) (p : ℤ[X]) : tnorm N (B1 * p) ≤ 14 * tnorm N p := by
  have heq : B1 * p =
      (C 1 - C 15 * X) * ((C 1 - C 14 * X) * ((C 1 - C 12 * X) *
        ((C 1 - C 12 * X) * ((C 2 - C 21 * X) * ((C 1 - C 10 * X) * p))))) := by
    unfold B1
    simp only [map_one, map_ofNat]
    ring
  rw [heq]
  have h0 : tnorm N p ≤ 1 * tnorm N p := by ring_nf; rfl
  have h1 := tnorm_linear_chain (a := 1) (b := 10) (by norm_num) (by norm_num) h0
  have h2 := tnorm_linear_chain (a := 2) (b := 21) (by norm_num) (by norm_num) h1
  have h3 := tnorm_linear_chain (a := 1) (b := 12) (by norm_num) (by norm_num) h2
  have h4 := tnorm_linear_chain (a := 1) (b := 12) (by norm_num) (by norm_num) h3
  have h5 := tnorm_linear_chain (a := 1) (b := 14) (by norm_num) (by norm_num) h4
  have h6 := tnorm_linear_chain (a := 1) (b := 15) (by norm_num) (by norm_num) h5
  refine h6.trans (mul_le_mul_of_nonneg_right (by norm_num) (tnorm_nonneg N p))
theorem tnorm_B1_pow_mul_le (N k : ℕ) (p : ℤ[X]) :
    tnorm N (B1 ^ k * p) ≤ 14 ^ k * tnorm N p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    calc tnorm N (B1 * (B1 ^ k * p)) ≤ 14 * tnorm N (B1 ^ k * p) := tnorm_B1_mul_le N _
      _ ≤ 14 * (14 ^ k * tnorm N p) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 14 ^ (k + 1) * tnorm N p := by rw [pow_succ', mul_assoc]
def S_aux (m : ℕ) : ℤ[X] := ∑ j ∈ range m, (C 6 * X) ^ j
theorem S_aux_succ (m : ℕ) : S_aux (m + 1) = 1 + C 6 * X * S_aux m := by
  rw [S_aux, sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [S_aux, mul_sum]
  refine sum_congr rfl fun j _ => by rw [pow_succ']
theorem tnorm_S_aux_mul_le (N m : ℕ) (p : ℤ[X]) :
    tnorm N (S_aux m * p) ≤ (16 / 13 : ℚ) * tnorm N p := by
  induction m with
  | zero =>
    simp only [S_aux, range_zero, sum_empty, zero_mul, tnorm, coeff_zero, Int.cast_zero,
      abs_zero, zero_mul, sum_const_zero]
    exact mul_nonneg (by norm_num) (tnorm_nonneg N p)
  | succ m ih =>
    have heq : S_aux (m + 1) * p = p + C 6 * (X * (S_aux m * p)) := by
      rw [S_aux_succ]; ring
    rw [heq]
    have h1 := tnorm_add_le N p (C 6 * (X * (S_aux m * p)))
    rw [tnorm_C_mul] at h1
    have h2 := tnorm_X_mul_le N (S_aux m * p)
    have h3 : |((6 : ℤ) : ℚ)| = 6 := by norm_num
    rw [h3] at h1
    linarith
theorem tnorm_S_pow_mul_le (N k m : ℕ) (p : ℤ[X]) :
    tnorm N (S k ^ m * p) ≤ (16 / 13 : ℚ) ^ m * tnorm N p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    have hS : S k = S_aux (2 * k + 1) := rfl
    calc tnorm N (S k * (S k ^ m * p)) ≤ (16 / 13 : ℚ) * tnorm N (S k ^ m * p) := by
          rw [hS]; exact tnorm_S_aux_mul_le N (2 * k + 1) _
      _ ≤ (16 / 13 : ℚ) * ((16 / 13 : ℚ) ^ m * tnorm N p) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (16 / 13 : ℚ) ^ (m + 1) * tnorm N p := by rw [pow_succ', mul_assoc]
theorem tnorm_one_le (N : ℕ) : tnorm N 1 ≤ 1 := by
  rcases N with _ | M
  · simp [tnorm]
  · rw [tnorm, sum_range_succ', Polynomial.coeff_one_zero, Int.cast_one, abs_one, pow_zero, mul_one]
    have h0 : (∑ k ∈ range M, |((1 : ℤ[X]).coeff (k + 1) : ℚ)| * (1 / 32 : ℚ) ^ (k + 1)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [ (show (1 : ℤ[X]).coeff (i + 1) = 0 by simp [coeff_one]), Int.cast_zero, abs_zero,
        zero_mul]
    linarith
theorem Uhat_coeff_two_mul_eq (k : ℕ) :
    (Uhat k).coeff (2 * k) = (B1 ^ k * S k ^ (2 * k + 1)).coeff (2 * k) := by
  set m := 2 * k + 1
  have hmod := modByMonic_add_div (B1 ^ k * S k ^ m) (X ^ m)
  have h1 := congrArg (fun p => p.coeff (2 * k)) hmod
  have hdvd : X ^ m ∣ X ^ m * ((B1 ^ k * S k ^ m) /ₘ X ^ m) := dvd_mul_right _ _
  have hzero : (X ^ m * ((B1 ^ k * S k ^ m) /ₘ X ^ m)).coeff (2 * k) = 0 :=
    (X_pow_dvd_iff.mp hdvd) (2 * k) (by omega)
  simp only [coeff_add, hzero, add_zero] at h1
  exact h1
theorem Uhat_top_coeff_abs_le (k : ℕ) :
    |(Uhat k).coeff (2 * k)| ≤ 2 * 21720 ^ k := by
  have hle : |((Uhat k).coeff (2 * k) : ℚ)| * (1 / 32 : ℚ) ^ (2 * k) ≤
      14 ^ k * (16 / 13 : ℚ) ^ (2 * k + 1) := by
    rw [Uhat_coeff_two_mul_eq]
    calc |((B1 ^ k * S k ^ (2 * k + 1)).coeff (2 * k) : ℚ)| * (1 / 32 : ℚ) ^ (2 * k)
        ≤ tnorm (2 * k + 1) (B1 ^ k * S k ^ (2 * k + 1)) :=
          coeff_le_tnorm (by omega) _
      _ = tnorm (2 * k + 1) (B1 ^ k * (S k ^ (2 * k + 1) * 1)) := by rw [mul_one]
      _ ≤ 14 ^ k * tnorm (2 * k + 1) (S k ^ (2 * k + 1) * 1) := tnorm_B1_pow_mul_le _ _ _
      _ ≤ 14 ^ k * ((16 / 13 : ℚ) ^ (2 * k + 1) * tnorm (2 * k + 1) 1) :=
          mul_le_mul_of_nonneg_left (tnorm_S_pow_mul_le _ _ _ _) (by positivity)
      _ ≤ 14 ^ k * ((16 / 13 : ℚ) ^ (2 * k + 1) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (tnorm_one_le _) (by positivity)) (by positivity)
      _ = 14 ^ k * (16 / 13 : ℚ) ^ (2 * k + 1) := by ring
  have hmul : |((Uhat k).coeff (2 * k) : ℚ)| ≤
      (16 / 13 : ℚ) * (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k := by
    have h32 : (0 : ℚ) < 32 ^ (2 * k) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hle h32.le
    have hcancel : (1 / 32 : ℚ) ^ (2 * k) * 32 ^ (2 * k) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_assoc, hcancel, mul_one] at h2
    refine h2.trans (le_of_eq ?_)
    rw [pow_succ, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    ring
  have hbound : |((Uhat k).coeff (2 * k) : ℚ)| ≤ 2 * (21720 : ℚ) ^ k := by
    refine hmul.trans ?_
    have hbase : (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ≤ 21720 := by norm_num
    have hpow : (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k ≤ (21720 : ℚ) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase k
    have h16 : (16 / 13 : ℚ) ≤ 2 := by norm_num
    calc (16 / 13 : ℚ) * (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k
        ≤ 2 * (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ ≤ 2 * (21720 : ℚ) ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
  exact_mod_cast hbound
end
end CollatzMCycles.Diophantine
end

-- Integral representation and error bounds (CollatzMCycles/Diophantine/PadeIntegrals.lean).
section
namespace CollatzMCycles.Diophantine
open Polynomial Finset intervalIntegral
noncomputable section
def N1_real (x : ℝ) : ℝ := (x - 28) * (x - 30) * (x - 35) ^ 2 * (x - 40) * (x - 42)
def F (k : ℕ) (x : ℝ) : ℝ := N1_real x ^ k / (x * (70 - x)) ^ (2 * k + 1)
theorem Pt_eq_sum (k : ℕ) : Pt k = ∑ j ∈ range (2 * k), C ((Pt k).coeff j) * X ^ j := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    exact Pt_coeff_eq_zero (by omega)
theorem Ut_eq_sum (k : ℕ) : Ut k = ∑ j ∈ range (2 * k + 1), C ((Ut k).coeff j) * X ^ j := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [Ut_coeff, ite_eq_right_iff.mpr fun hle => absurd hle (by omega)]
theorem eval_N1 (x : ℝ) : (N1.map (Int.castRingHom ℝ)).eval x = N1_real x := by
  simp [N1, N1_real]
theorem eval_Pt (k : ℕ) (x : ℝ) :
    ((Pt k).map (Int.castRingHom ℝ)).eval x =
      ∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j := by
  conv_lhs => rw [Pt_eq_sum k]
  simp [Polynomial.map_sum, Polynomial.eval_finsetSum]
theorem eval_Ut (k : ℕ) (x : ℝ) :
    ((Ut k).map (Int.castRingHom ℝ)).eval x =
      ∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * x ^ j := by
  conv_lhs => rw [Ut_eq_sum k]
  simp [Polynomial.map_sum, Polynomial.eval_finsetSum]
theorem eval_Ut_comp_refl (k : ℕ) (x : ℝ) :
    (((Ut k).comp (C 70 - X)).map (Int.castRingHom ℝ)).eval x =
      ∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * (70 - x) ^ j := by
  rw [Polynomial.map_comp, Polynomial.eval_comp]
  have h70 : ((C 70 - X : ℤ[X]).map (Int.castRingHom ℝ)).eval x = 70 - x := by simp
  rw [h70, eval_Ut]
theorem seventy_mul_N1_pow_eq (k : ℕ) (x : ℝ) :
    70 * N1_real x ^ k =
      (x * (70 - x)) ^ (2 * k + 1) * (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j) +
      (∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * x ^ j) * (70 - x) ^ (2 * k + 1) +
      (∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * (70 - x) ^ j) * x ^ (2 * k + 1) := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval x) (Num_eq k)
  unfold Num at h
  have hC70 : ((C 70 : ℤ[X]).map (Int.castRingHom ℝ)).eval x = 70 := by simp
  have hcomp := eval_Ut_comp_refl k x
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, eval_N1, eval_Pt, eval_Ut, hC70, hcomp] at h
  linarith
def Phi (k : ℕ) (x : ℝ) : ℝ :=
  ((Uhat k).coeff (2 * k) : ℝ) * (Real.log x - Real.log (70 - x)) +
  (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * (x ^ (j + 1) / (j + 1 : ℝ))) +
  (∑ j ∈ range (2 * k), (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
    (((70 - x) ^ (2 * k - j))⁻¹ - (x ^ (2 * k - j))⁻¹))
def rho_scaled (k : ℕ) (C : ℝ) : ℝ :=
  (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * ((C ^ (j + 1) - 35 ^ (j + 1)) / (j + 1 : ℝ))) +
  (∑ j ∈ range (2 * k), (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
    (((70 - C) ^ (2 * k - j))⁻¹ - (C ^ (2 * k - j))⁻¹))
theorem Phi_sub_thirty_five (k : ℕ) (C : ℝ) :
    Phi k C - Phi k 35 =
      ((Uhat k).coeff (2 * k) : ℝ) * (Real.log C - Real.log (70 - C)) + rho_scaled k C := by
  unfold Phi rho_scaled
  have hlog : Real.log (35 : ℝ) - Real.log (70 - 35) = 0 := by norm_num
  have hpol : ∀ j ∈ range (2 * k),
      (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
        (((70 - (35 : ℝ)) ^ (2 * k - j))⁻¹ - ((35 : ℝ) ^ (2 * k - j))⁻¹) = 0 := by
    intro j _
    norm_num
  rw [hlog, mul_zero, zero_add, sum_eq_zero hpol, add_zero]
  have hpt : (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * (C ^ (j + 1) / (j + 1 : ℝ))) -
      (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * ((35 : ℝ) ^ (j + 1) / (j + 1 : ℝ))) =
      ∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * ((C ^ (j + 1) - 35 ^ (j + 1)) / (j + 1 : ℝ)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => by ring
  linarith
theorem hasDerivAt_inv_pow {x : ℝ} (hx : x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ => (t ^ m)⁻¹) (-(m : ℝ) * (x ^ (m + 1))⁻¹) x := by
  have h1 := (hasDerivAt_pow m x).inv (pow_ne_zero m hx)
  refine h1.congr_deriv ?_
  have hxm : x ^ m = x ^ (m - 1) * x := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hx1 : x ^ (m + 1) = x ^ (m - 1) * x ^ 2 := by
    rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  rw [hxm, hx1]
  have hy : x ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hx
  generalize x ^ (m - 1) = y at hy ⊢
  field_simp [hx, hy]
theorem hasDerivAt_inv_seventy_sub_pow {x : ℝ} (hx : 70 - x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ => ((70 - t) ^ m)⁻¹) ((m : ℝ) * ((70 - x) ^ (m + 1))⁻¹) x := by
  have hsub : HasDerivAt (fun t : ℝ => 70 - t) (-1) x := by
    have h := (hasDerivAt_const x (70 : ℝ)).sub (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => ((70 - t) ^ m)⁻¹)
      (-(↑m * (70 - x) ^ (m - 1) * -1) / ((70 - x) ^ m) ^ 2) x :=
    (hsub.pow m).inv (pow_ne_zero m hx)
  refine h1.congr_deriv ?_
  have hxm : (70 - x) ^ m = (70 - x) ^ (m - 1) * (70 - x) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hx1 : (70 - x) ^ (m + 1) = (70 - x) ^ (m - 1) * (70 - x) ^ 2 := by
    rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  rw [hxm, hx1]
  have hy : (70 - x) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hx
  generalize (70 - x) ^ (m - 1) = y at hy ⊢
  field_simp [hx, hy]
theorem hasDerivAt_Phi (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx70 : x < 70) :
    HasDerivAt (Phi k) (70 * F k x) x := by
  have hne0 : x ≠ 0 := hx0.ne'
  have hne70 : 70 - x ≠ 0 := by linarith
  have hlog1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hne0
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (70 - t)) (-(70 - x)⁻¹) x := by
    have hsub : HasDerivAt (fun t : ℝ => 70 - t) (-1) x := by
      have h := (hasDerivAt_const x (70 : ℝ)).sub (hasDerivAt_id x)
      exact h.congr_deriv (by ring)
    have h := hsub.log hne70
    refine h.congr_deriv (by ring)
  have hA : HasDerivAt
      (fun t : ℝ => ((Uhat k).coeff (2 * k) : ℝ) * (Real.log t - Real.log (70 - t)))
      (((Uhat k).coeff (2 * k) : ℝ) * (x⁻¹ + (70 - x)⁻¹)) x := by
    have h := (hlog1.sub hlog2).const_mul ((Uhat k).coeff (2 * k) : ℝ)
    refine h.congr_deriv (by ring)
  have hB : HasDerivAt
      (fun t : ℝ => ∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * (t ^ (j + 1) / (j + 1 : ℝ)))
      (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j) x := by
    have h := HasDerivAt.fun_sum fun j (_ : j ∈ range (2 * k)) =>
      ((hasDerivAt_pow (j + 1) x).div_const (j + 1 : ℝ)).const_mul ((Pt k).coeff j : ℝ)
    refine h.congr_deriv ?_
    refine sum_congr rfl fun j _ => ?_
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hj]
  have hC : HasDerivAt
      (fun t : ℝ => ∑ j ∈ range (2 * k), (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
        (((70 - t) ^ (2 * k - j))⁻¹ - (t ^ (2 * k - j))⁻¹))
      (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) *
        (((70 - x) ^ (2 * k - j + 1))⁻¹ + (x ^ (2 * k - j + 1))⁻¹)) x := by
    have h := HasDerivAt.fun_sum fun j (hj : j ∈ range (2 * k)) => by
      have hm : 1 ≤ 2 * k - j := by rw [mem_range] at hj; omega
      exact ((hasDerivAt_inv_seventy_sub_pow hne70 (2 * k - j) hm).sub
        (hasDerivAt_inv_pow hne0 (2 * k - j) hm)).const_mul (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ))
    refine h.congr_deriv ?_
    refine sum_congr rfl fun j hj => ?_
    have hm : (2 * k - j : ℕ) ≠ 0 := by rw [mem_range] at hj; omega
    have hmR : ((2 * k - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp [hmR]
    ring
  have hsum : HasDerivAt (Phi k)
      (((Uhat k).coeff (2 * k) : ℝ) * (x⁻¹ + (70 - x)⁻¹) +
        (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j) +
        (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) *
          (((70 - x) ^ (2 * k - j + 1))⁻¹ + (x ^ (2 * k - j + 1))⁻¹))) x :=
    (hA.add hB).add hC
  refine hsum.congr_deriv ?_
  have hprod_ne : (x * (70 - x)) ^ (2 * k + 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hne0 hne70)
  apply mul_right_cancel₀ hprod_ne
  unfold F
  rw [mul_assoc, div_mul_cancel₀ _ hprod_ne, seventy_mul_N1_pow_eq]
  have hUt_top : ((Ut k).coeff (2 * k) : ℝ) = ((Uhat k).coeff (2 * k) : ℝ) := by
    rw [Ut_coeff_of_le (le_rfl), Nat.sub_self, pow_zero, one_mul]
  rw [sum_range_succ (n := 2 * k), sum_range_succ (n := 2 * k), hUt_top]
  have hterm1 : (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) *
      (((70 - x) ^ (2 * k - j + 1))⁻¹ + (x ^ (2 * k - j + 1))⁻¹)) * (x * (70 - x)) ^ (2 * k + 1) =
      (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) * x ^ j) * (70 - x) ^ (2 * k + 1) +
      (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) * (70 - x) ^ j) * x ^ (2 * k + 1) := by
    rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj_eq : j + (2 * k - j + 1) = 2 * k + 1 := by omega
    have hx_split : x ^ (2 * k + 1) = x ^ j * x ^ (2 * k - j + 1) := by rw [← pow_add, hj_eq]
    have h70_split : (70 - x) ^ (2 * k + 1) = (70 - x) ^ j * (70 - x) ^ (2 * k - j + 1) := by
      rw [← pow_add, hj_eq]
    rw [mul_pow]
    have h1 : (x ^ (2 * k - j + 1))⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        x ^ j * (70 - x) ^ (2 * k + 1) := by
      rw [hx_split]
      have ha : x ^ (2 * k - j + 1) ≠ 0 := pow_ne_zero _ hne0
      generalize x ^ (2 * k - j + 1) = a at ha ⊢
      field_simp [ha]
    have h2 : ((70 - x) ^ (2 * k - j + 1))⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        (70 - x) ^ j * x ^ (2 * k + 1) := by
      rw [h70_split]
      have ha : (70 - x) ^ (2 * k - j + 1) ≠ 0 := pow_ne_zero _ hne70
      generalize (70 - x) ^ (2 * k - j + 1) = a at ha ⊢
      field_simp [ha]
    linear_combination ((Ut k).coeff j : ℝ) * h1 + ((Ut k).coeff j : ℝ) * h2
  have htop : (((Uhat k).coeff (2 * k) : ℝ) * (x⁻¹ + (70 - x)⁻¹)) * (x * (70 - x)) ^ (2 * k + 1) =
      ((Uhat k).coeff (2 * k) : ℝ) * x ^ (2 * k) * (70 - x) ^ (2 * k + 1) +
      ((Uhat k).coeff (2 * k) : ℝ) * (70 - x) ^ (2 * k) * x ^ (2 * k + 1) := by
    rw [mul_pow]
    have hx1 : x⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        x ^ (2 * k) * (70 - x) ^ (2 * k + 1) := by
      rw [pow_succ' x (2 * k), mul_assoc, inv_mul_cancel_left₀ hne0]
    have h701 : (70 - x)⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        (70 - x) ^ (2 * k) * x ^ (2 * k + 1) := by
      rw [pow_succ' (70 - x) (2 * k), mul_left_comm (x ^ (2 * k + 1)), ← mul_assoc,
        inv_mul_cancel₀ hne70, one_mul, mul_comm]
    linear_combination ((Uhat k).coeff (2 * k) : ℝ) * hx1 + ((Uhat k).coeff (2 * k) : ℝ) * h701
  rw [add_mul, add_mul, htop, hterm1]
  ring
theorem continuousOn_F (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b < 70) (hab : a ≤ b) :
    ContinuousOn (F k) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hId : Continuous (fun x : ℝ => x) := continuous_id
  have hN : Continuous N1_real :=
    (((((hId.sub continuous_const).mul (hId.sub continuous_const)).mul
      ((hId.sub continuous_const).pow 2)).mul (hId.sub continuous_const)).mul
      (hId.sub continuous_const))
  have hD : Continuous (fun x : ℝ => x * (70 - x)) :=
    hId.mul (continuous_const.sub hId)
  unfold F
  refine ContinuousOn.div (hN.pow k).continuousOn (hD.pow (2 * k + 1)).continuousOn ?_
  intro x hx
  rcases hx with ⟨hxa, hxb⟩
  change (x * (70 - x)) ^ (2 * k + 1) ≠ 0
  exact pow_ne_zero _ (mul_ne_zero (ne_of_gt (lt_of_lt_of_le ha hxa))
    (ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hxb hb))))
theorem integral_seventy_mul_F (k : ℕ) {C : ℝ} (hC1 : 35 ≤ C) (hC2 : C ≤ 42) :
    ∫ x in (35 : ℝ)..C, 70 * F k x =
      ((Uhat k).coeff (2 * k) : ℝ) * Real.log (C / (70 - C)) + rho_scaled k C := by
  have hderiv : ∀ x ∈ Set.uIcc (35 : ℝ) C, HasDerivAt (Phi k) (70 * F k x) x := by
    intro x hx
    rw [Set.uIcc_of_le hC1] at hx
    exact hasDerivAt_Phi k (by linarith [hx.1]) (by linarith [hx.2])
  have hint : IntervalIntegrable (fun x => 70 * F k x) MeasureTheory.volume 35 C :=
    ((continuousOn_const.mul (continuousOn_F k (by norm_num) (by linarith) hC1))).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, Phi_sub_thirty_five,
    Real.log_div (by linarith) (by linarith)]
def D_quot (k m : ℕ) : ℕ := D (2 * k) / m
theorem D_quot_cast_eq {k m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * k) :
    (D_quot k m : ℝ) = (D (2 * k) : ℝ) / (m : ℝ) := by
  unfold D_quot
  exact Nat.cast_div (dvd_D hm1 hm2) (Nat.cast_ne_zero.mpr (by omega))
def P1_int (k : ℕ) : ℤ :=
  -(∑ j ∈ range (2 * k), 4 ^ k * (Pt k).coeff j * (D_quot k (j + 1) : ℤ) *
      (40 ^ (j + 1) - 35 ^ (j + 1)) +
    ∑ j ∈ range (2 * k), (Uhat k).coeff j * (D_quot k (2 * k - j) : ℤ) *
      (4 ^ k * 14 ^ (2 * k - j) - 2 ^ j * 21 ^ (2 * k - j)))
def P2_int (k : ℕ) : ℤ :=
  -(∑ j ∈ range (2 * k), 4 ^ k * (Pt k).coeff j * (D_quot k (j + 1) : ℤ) *
      (42 ^ (j + 1) - 35 ^ (j + 1)) +
    ∑ j ∈ range (2 * k), (Uhat k).coeff j * (D_quot k (2 * k - j) : ℤ) *
      4 ^ k * (15 ^ (2 * k - j) - 10 ^ (2 * k - j)))
theorem P1_int_eq (k : ℕ) :
    -(P1_int k : ℝ) = 4 ^ k * (D (2 * k) : ℝ) * rho_scaled k 40 := by
  unfold P1_int rho_scaled
  push_cast
  rw [neg_neg, mul_add]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega)]
    push_cast
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega), Ut_coeff_of_le (by omega)]
    push_cast
    set m := 2 * k - j
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ m := by
      have : 2 * k = j + m := by omega
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, this, pow_add]
    rw [show (70 - 40 : ℝ) = 30 by norm_num, ← inv_pow, ← inv_pow,
      show (14 : ℝ) = 420 * 30⁻¹ by norm_num, show (21 : ℝ) = 2 * (420 * 40⁻¹) by norm_num,
      mul_pow, mul_pow, mul_pow, h4]
    ring
theorem P2_int_eq (k : ℕ) :
    -(P2_int k : ℝ) = 4 ^ k * (D (2 * k) : ℝ) * rho_scaled k 42 := by
  unfold P2_int rho_scaled
  push_cast
  rw [neg_neg, mul_add]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega)]
    push_cast
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega), Ut_coeff_of_le (by omega)]
    push_cast
    set m := 2 * k - j
    rw [show (70 - 42 : ℝ) = 28 by norm_num, ← inv_pow, ← inv_pow,
      show (15 : ℝ) = 420 * 28⁻¹ by norm_num, show (10 : ℝ) = 420 * 42⁻¹ by norm_num,
      mul_pow, mul_pow]
    ring
def J1 (k : ℕ) : ℝ := ∫ x in (35 : ℝ)..40, F k x
def J2 (k : ℕ) : ℝ := ∫ x in (35 : ℝ)..42, F k x
theorem N1_real_eq_y (x : ℝ) :
    N1_real x = (x - 35) ^ 2 * ((x - 35) ^ 2 - 25) * ((x - 35) ^ 2 - 49) := by
  unfold N1_real; ring
theorem denom_eq_y (x : ℝ) : x * (70 - x) = 1225 - (x - 35) ^ 2 := by ring
theorem N1_real_nonneg {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) : 0 ≤ N1_real x := by
  rw [N1_real_eq_y]
  set y := (x - 35) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy25 : y ≤ 25 := by nlinarith
  have : (y - 25) * (y - 49) = (25 - y) * (49 - y) := by ring
  rw [mul_assoc, this]
  exact mul_nonneg hy0 (mul_nonneg (by linarith) (by linarith))
theorem N1_real_upper_35_40 {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) :
    N1_real x ≤ (1 / 200 : ℝ) * (x * (70 - x)) ^ 2 := by
  rw [N1_real_eq_y, denom_eq_y]
  set y := (x - 35) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy25 : y ≤ 25 := by nlinarith
  have h1 : 0 ≤ (10529 - 200 * y) * (3 * y - 32) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (y - 8) ^ 2 := sq_nonneg _
  have hid : 9 * ((1225 - y) ^ 2 - 200 * (y * (y - 25) * (y - 49))) =
      (10529 - 200 * y) * (3 * y - 32) ^ 2 + 48 * (y - 8) ^ 2 + 86 * y + 2720857 := by ring
  linarith
theorem N1_real_lower_37_39 {x : ℝ} (hx1 : 37 ≤ x) (hx2 : x ≤ 39) :
    (1 / 500 : ℝ) * (x * (70 - x)) ^ 2 ≤ N1_real x := by
  rw [N1_real_eq_y, denom_eq_y]
  set y := (x - 35) ^ 2
  have hy4 : 4 ≤ y := by nlinarith
  have hy16 : y ≤ 16 := by nlinarith
  have h1 : 0 ≤ (27001 - 500 * y) * (y - 4) * (16 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hid : 500 * (y * (y - 25) * (y - 49)) - (1225 - y) ^ 2 =
      (27001 - 500 * y) * (y - 4) * (16 - y) + 42930 * y + 227439 := by ring
  linarith
theorem N1_real_nonpos_40_42 {x : ℝ} (hx1 : 40 ≤ x) (hx2 : x ≤ 42) : N1_real x ≤ 0 := by
  rw [N1_real_eq_y]
  set y := (x - 35) ^ 2
  have hy25 : 25 ≤ y := by nlinarith
  have hy49 : y ≤ 49 := by nlinarith
  have : y * (y - 25) * (y - 49) = -(y * (y - 25) * (49 - y)) := by ring
  rw [this, neg_nonpos]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
theorem neg_N1_real_upper_40_42 {x : ℝ} (_hx1 : 40 ≤ x) (_hx2 : x ≤ 42) :
    -N1_real x ≤ (1 / 200 : ℝ) * (x * (70 - x)) ^ 2 := by
  rw [N1_real_eq_y, denom_eq_y]
  set y := (x - 35) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have h1 : 0 ≤ (200 * y + 801) * (y - 39) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hid : (1225 - y) ^ 2 - 200 * (-(y * (y - 25) * (y - 49))) =
      (200 * y + 801) * (y - 39) ^ 2 + 828 * y + 282304 := by ring
  linarith
theorem F_nonneg_35_40 (k : ℕ) {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) : 0 ≤ F k x := by
  unfold F
  have h1 := N1_real_nonneg hx1 hx2
  have h2 : 0 < x * (70 - x) := mul_pos (by linarith) (by linarith)
  positivity
theorem F_upper_35_40 (k : ℕ) {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) :
    F k x ≤ (1 / 1200 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold F
  have hd : 1200 ≤ x * (70 - x) := by
    rw [denom_eq_y]
    have : (x - 35) ^ 2 ≤ 25 := by nlinarith
    linarith
  have hd_pos : 0 < x * (70 - x) := by linarith
  have hnum : N1_real x ^ k ≤ (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
    calc N1_real x ^ k ≤ ((1 / 200 : ℝ) * (x * (70 - x)) ^ 2) ^ k :=
          pow_le_pow_left₀ (N1_real_nonneg hx1 hx2) (N1_real_upper_35_40 hx1 hx2) k
      _ = (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
          rw [mul_pow (1 / 200 : ℝ), ← pow_mul]
  rw [pow_succ (x * (70 - x)) (2 * k), ← div_div]
  have hdiv : N1_real x ^ k / (x * (70 - x)) ^ (2 * k) ≤ (1 / 200 : ℝ) ^ k :=
    (div_le_iff₀ (by positivity)).mpr hnum
  calc N1_real x ^ k / (x * (70 - x)) ^ (2 * k) / (x * (70 - x))
      ≤ (1 / 200 : ℝ) ^ k / (x * (70 - x)) := div_le_div_of_nonneg_right hdiv hd_pos.le
    _ ≤ (1 / 200 : ℝ) ^ k / 1200 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = (1 / 1200 : ℝ) * (1 / 200 : ℝ) ^ k := by ring
theorem F_lower_37_39 (k : ℕ) {x : ℝ} (hx1 : 37 ≤ x) (hx2 : x ≤ 39) :
    (1 / 1225 : ℝ) * (1 / 500 : ℝ) ^ k ≤ F k x := by
  unfold F
  have hd_le : x * (70 - x) ≤ 1225 := by
    rw [denom_eq_y]
    have : 0 ≤ (x - 35) ^ 2 := sq_nonneg _
    linarith
  have hd_pos : 0 < x * (70 - x) := mul_pos (by linarith) (by linarith)
  have hnum : (1 / 500 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) ≤ N1_real x ^ k := by
    calc (1 / 500 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k)
        = ((1 / 500 : ℝ) * (x * (70 - x)) ^ 2) ^ k := by
          rw [mul_pow (1 / 500 : ℝ), ← pow_mul]
      _ ≤ N1_real x ^ k := pow_le_pow_left₀ (by positivity) (N1_real_lower_37_39 hx1 hx2) k
  rw [pow_succ (x * (70 - x)) (2 * k), ← div_div]
  have hdiv : (1 / 500 : ℝ) ^ k ≤ N1_real x ^ k / (x * (70 - x)) ^ (2 * k) :=
    (le_div_iff₀ (by positivity)).mpr hnum
  calc (1 / 1225 : ℝ) * (1 / 500 : ℝ) ^ k
      = (1 / 500 : ℝ) ^ k / 1225 := by ring
    _ ≤ (1 / 500 : ℝ) ^ k / (x * (70 - x)) :=
        div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
    _ ≤ N1_real x ^ k / (x * (70 - x)) ^ (2 * k) / (x * (70 - x)) :=
        div_le_div_of_nonneg_right hdiv hd_pos.le
theorem F_nonpos_40_42 {k : ℕ} (hk : Odd k) {x : ℝ} (hx1 : 40 ≤ x) (hx2 : x ≤ 42) :
    F k x ≤ 0 := by
  unfold F
  have h1 : N1_real x ^ k ≤ 0 := Odd.pow_nonpos hk (N1_real_nonpos_40_42 hx1 hx2)
  have h2 : 0 < (x * (70 - x)) ^ (2 * k + 1) := by
    have : 0 < x * (70 - x) := mul_pos (by linarith) (by linarith)
    positivity
  exact div_nonpos_of_nonpos_of_nonneg h1 h2.le
theorem neg_F_upper_40_42 {k : ℕ} (hk : Odd k) {x : ℝ} (hx1 : 40 ≤ x) (hx2 : x ≤ 42) :
    -F k x ≤ (1 / 1176 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold F
  rw [← neg_div, ← hk.neg_pow]
  have hd : 1176 ≤ x * (70 - x) := by
    rw [denom_eq_y]
    have : (x - 35) ^ 2 ≤ 49 := by nlinarith
    linarith
  have hd_pos : 0 < x * (70 - x) := by linarith
  have hneg_nonneg : 0 ≤ -N1_real x := neg_nonneg.mpr (N1_real_nonpos_40_42 hx1 hx2)
  have hnum : (-N1_real x) ^ k ≤ (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
    calc (-N1_real x) ^ k ≤ ((1 / 200 : ℝ) * (x * (70 - x)) ^ 2) ^ k :=
          pow_le_pow_left₀ hneg_nonneg (neg_N1_real_upper_40_42 hx1 hx2) k
      _ = (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
          rw [mul_pow (1 / 200 : ℝ), ← pow_mul]
  rw [pow_succ (x * (70 - x)) (2 * k), ← div_div]
  have hdiv : (-N1_real x) ^ k / (x * (70 - x)) ^ (2 * k) ≤ (1 / 200 : ℝ) ^ k :=
    (div_le_iff₀ (by positivity)).mpr hnum
  calc (-N1_real x) ^ k / (x * (70 - x)) ^ (2 * k) / (x * (70 - x))
      ≤ (1 / 200 : ℝ) ^ k / (x * (70 - x)) := div_le_div_of_nonneg_right hdiv hd_pos.le
    _ ≤ (1 / 200 : ℝ) ^ k / 1176 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = (1 / 1176 : ℝ) * (1 / 200 : ℝ) ^ k := by ring
theorem J1_upper (k : ℕ) : J1 k ≤ (1 / 240 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold J1
  have hint : IntervalIntegrable (F k) MeasureTheory.volume 35 40 :=
    (continuousOn_F k (a := 35) (b := 40) (by norm_num) (by norm_num)
      (by norm_num)).intervalIntegrable
  have hle := integral_mono_on (a := 35) (b := 40) (by norm_num) hint intervalIntegrable_const
    fun x hx => F_upper_35_40 k hx.1 hx.2
  rw [integral_const, smul_eq_mul] at hle
  linarith
theorem J1_lower (k : ℕ) : (2 / 1225 : ℝ) * (1 / 500 : ℝ) ^ k ≤ J1 k := by
  unfold J1
  have hcont := continuousOn_F k (a := 35) (b := 40) (by norm_num) (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num)] at hcont
  have hint1 : IntervalIntegrable (F k) MeasureTheory.volume 35 37 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hint2 : IntervalIntegrable (F k) MeasureTheory.volume 37 39 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hint3 : IntervalIntegrable (F k) MeasureTheory.volume 39 40 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hsplit1 := integral_add_adjacent_intervals hint1 (hint2.trans hint3)
  have hsplit2 := integral_add_adjacent_intervals hint2 hint3
  have hpos1 : 0 ≤ ∫ x in (35 : ℝ)..37, F k x :=
    integral_nonneg (by norm_num) fun x hx => F_nonneg_35_40 k hx.1 (by linarith [hx.2])
  have hpos3 : 0 ≤ ∫ x in (39 : ℝ)..40, F k x :=
    integral_nonneg (by norm_num) fun x hx => F_nonneg_35_40 k (by linarith [hx.1]) hx.2
  have hmid := integral_mono_on (a := 37) (b := 39) (by norm_num) intervalIntegrable_const hint2
    fun x hx => F_lower_37_39 k hx.1 hx.2
  rw [integral_const, smul_eq_mul] at hmid
  linarith
theorem J1_pos (k : ℕ) : 0 < J1 k :=
  lt_of_lt_of_le (by positivity) (J1_lower k)
theorem J1_sub_J2_bounds {k : ℕ} (hk : Odd k) :
    0 ≤ J1 k - J2 k ∧ J1 k - J2 k ≤ (1 / 588 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold J1 J2
  have hcont := continuousOn_F k (a := 35) (b := 42) (by norm_num) (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num)] at hcont
  have hint1 : IntervalIntegrable (F k) MeasureTheory.volume 35 40 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hint2 : IntervalIntegrable (F k) MeasureTheory.volume 40 42 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hsplit := integral_add_adjacent_intervals hint1 hint2
  have hsub : (∫ x in (35 : ℝ)..40, F k x) - (∫ x in (35 : ℝ)..42, F k x) =
      ∫ x in (40 : ℝ)..42, -F k x := by
    rw [integral_neg]
    linarith
  rw [hsub]
  refine ⟨?_, ?_⟩
  · exact integral_nonneg (by norm_num) fun x hx => neg_nonneg.mpr (F_nonpos_40_42 hk hx.1 hx.2)
  · have hint2_neg : IntervalIntegrable (fun x => -F k x) MeasureTheory.volume 40 42 := hint2.neg
    have hle := integral_mono_on (a := 40) (b := 42) (by norm_num)
      hint2_neg intervalIntegrable_const fun x hx => neg_F_upper_40_42 hk hx.1 hx.2
    rw [integral_const, smul_eq_mul] at hle
    linarith
end
end CollatzMCycles.Diophantine
end

-- Effective logarithmic linear-form estimate (CollatzMCycles/Diophantine/Measure.lean).
section
namespace CollatzMCycles.Diophantine
noncomputable section
def l1 : ℝ := Real.log (4 / 3)
def l2 : ℝ := Real.log (3 / 2)
theorem lambda_eq (K L : ℕ) :
    ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 =
      (L : ℝ) * l1 - ((K : ℝ) - L) * l2 := by
  unfold l1 l2
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h43, h32]
  ring
theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith
theorem l1_ge : (1 / 4 : ℝ) ≤ l1 := by
  unfold l1
  have := one_sub_inv_le_log (x := 4 / 3) (by norm_num)
  linarith
theorem l2_le : l2 ≤ 1 / 2 := by
  unfold l2
  have := Real.log_le_sub_one_of_pos (x := 3 / 2) (by norm_num)
  linarith
theorem l2_nonneg : 0 ≤ l2 := by
  unfold l2
  exact Real.log_nonneg (by norm_num)
theorem l2_sub_l1_ge : (1 / 9 : ℝ) ≤ l2 - l1 := by
  unfold l1 l2
  have h : Real.log (3 / 2 : ℝ) - Real.log (4 / 3) = Real.log (9 / 8) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h1 := one_sub_inv_le_log (x := 9 / 8) (by norm_num)
  linarith
theorem L_pos_and_lt_K {K L : ℕ}
    (h0 : 0 < ((K : ℝ) + L) * Real.log 2 - K * Real.log 3)
    (h1 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < (K : ℝ) / 4) :
    1 ≤ L ∧ L < K := by
  rw [lambda_eq] at h0 h1
  have hl1 := l1_ge
  have hl2 := l2_nonneg
  refine ⟨?_, ?_⟩
  · by_contra hL
    have hL0 : L = 0 := by omega
    subst hL0
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_sub] at h0
    have : 0 ≤ (K : ℝ) * l2 := mul_nonneg (Nat.cast_nonneg K) hl2
    linarith
  · by_contra hKL
    have hKL' : (K : ℝ) ≤ L := by exact_mod_cast (by omega : K ≤ L)
    have hsub : ((K : ℝ) - L) * l2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hl2
    have hL_ge : (K : ℝ) / 4 ≤ (L : ℝ) * l1 := by
      calc (K : ℝ) / 4 ≤ (L : ℝ) * (1 / 4) := by linarith
        _ ≤ (L : ℝ) * l1 := mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg L)
    linarith
theorem bad_case_bound {K L : ℕ} (hL1 : 1 ≤ L) (hLK : L < K)
    {r P1 P2 : ℤ} {J1_val J2_val D_val : ℝ}
    (hD : 0 < D_val) (hJ1 : 0 < J1_val) (hJ2 : J2_val ≤ J1_val)
    (he1 : (r : ℝ) * l1 - P1 = D_val * J1_val)
    (he2 : (r : ℝ) * l2 - P2 = D_val * J2_val)
    (hLam : 0 < (L : ℝ) * l1 - ((K : ℝ) - L) * l2)
    (hsmall : (K : ℝ) * (|((r : ℝ) * l1 - P1)| + |((r : ℝ) * l2 - P2)|) ≤ 1 / 2) :
    (2 / 9 : ℝ) * D_val * J1_val / (|(r : ℝ)| + 1) ≤
      (L : ℝ) * l1 - ((K : ℝ) - L) * l2 := by
  set Lam := (L : ℝ) * l1 - ((K : ℝ) - L) * l2
  set eps1 := (r : ℝ) * l1 - P1
  set eps2 := (r : ℝ) * l2 - P2
  rw [div_le_iff₀ (by positivity)]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hKL_nonneg : 0 ≤ (K : ℝ) - L := by
    have : (L : ℝ) ≤ K := by exact_mod_cast hLK.le
    linarith
  have heps_nonneg : 0 ≤ |eps1| + |eps2| := by positivity
  have heps_sum : |eps1| + |eps2| ≤ 1 / 2 := by nlinarith
  have heps1 : |eps1| ≤ 1 / 2 := by linarith [abs_nonneg eps2]
  have heps2 : |eps2| ≤ 1 / 2 := by linarith [abs_nonneg eps1]
  have hcomb : |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2| ≤ 1 / 2 := by
    have htri : |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2| ≤
        (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| := by
      calc |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2|
          ≤ |(L : ℝ) * eps1| + |((K : ℝ) - L) * eps2| := abs_sub _ _
        _ = (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hKL_nonneg]
    have hleK : (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| ≤ (K : ℝ) * (|eps1| + |eps2|) := by
      have hid : (K : ℝ) * (|eps1| + |eps2|) - ((L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2|) =
          ((K : ℝ) - L) * |eps1| + (L : ℝ) * |eps2| := by ring
      have hpos : 0 ≤ ((K : ℝ) - L) * |eps1| + (L : ℝ) * |eps2| := by positivity
      linarith
    linarith
  set N : ℤ := (L : ℤ) * P1 - ((K : ℤ) - L) * P2
  rcases eq_or_ne N 0 with hN | hN
  · have hN_real : (L : ℝ) * (P1 : ℝ) - ((K : ℝ) - L) * (P2 : ℝ) = 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hN
      simpa [N] using this
    have hid : (P2 : ℝ) * Lam =
        (L : ℝ) * (l2 * eps1 - l1 * eps2) + l2 * ((L : ℝ) * (P1 : ℝ) - ((K : ℝ) - L) * (P2 : ℝ)) := by
      unfold Lam eps1 eps2
      ring
    rw [hN_real, mul_zero, add_zero] at hid
    have hW : (1 / 9 : ℝ) * D_val * J1_val ≤ l2 * eps1 - l1 * eps2 := by
      rw [he1, he2]
      have hl1 := l1_ge
      have hl21 := l2_sub_l1_ge
      have h1 : l1 * J2_val ≤ l1 * J1_val := mul_le_mul_of_nonneg_left hJ2 (by linarith)
      have h2 : (1 / 9 : ℝ) * J1_val ≤ (l2 - l1) * J1_val :=
        mul_le_mul_of_nonneg_right hl21 hJ1.le
      nlinarith
    have hW_pos : 0 < (1 / 9 : ℝ) * D_val * J1_val := by positivity
    have hP2Lam : (1 / 9 : ℝ) * D_val * J1_val ≤ (P2 : ℝ) * Lam := by nlinarith
    have hr_l2 : (r : ℝ) * l2 ≤ |(r : ℝ)| * (1 / 2) := by
      calc (r : ℝ) * l2 ≤ |(r : ℝ) * l2| := le_abs_self _
        _ = |(r : ℝ)| * l2 := by rw [abs_mul, abs_of_nonneg l2_nonneg]
        _ ≤ |(r : ℝ)| * (1 / 2) := mul_le_mul_of_nonneg_left l2_le (abs_nonneg _)
    have hneg_eps2 : -eps2 ≤ |eps2| := neg_le_abs _
    have hP2_eq : (P2 : ℝ) = (r : ℝ) * l2 - eps2 := by unfold eps2; ring
    have hP2_le : (P2 : ℝ) ≤ (|(r : ℝ)| + 1) / 2 := by linarith
    have hLam_mul : (P2 : ℝ) * Lam ≤ ((|(r : ℝ)| + 1) / 2) * Lam :=
      mul_le_mul_of_nonneg_right hP2_le hLam.le
    linarith
  · have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
    have hid : (N : ℝ) = (r : ℝ) * Lam + (-((L : ℝ) * eps1 - ((K : ℝ) - L) * eps2)) := by
      unfold Lam eps1 eps2 N
      push_cast
      ring
    have htri2 := abs_add_le ((r : ℝ) * Lam) (-((L : ℝ) * eps1 - ((K : ℝ) - L) * eps2))
    rw [← hid, abs_neg, abs_mul, abs_of_pos hLam] at htri2
    have hrLam : (1 / 2 : ℝ) ≤ |(r : ℝ)| * Lam := by linarith
    have hDJ1 : D_val * J1_val ≤ 1 / 2 := by
      rw [← he1]
      exact (le_abs_self eps1).trans heps1
    nlinarith
def r_int (k : ℕ) : ℤ := 4 ^ k * (D (2 * k) : ℤ) * (Uhat k).coeff (2 * k)
def D_scale (k : ℕ) : ℝ := 70 * 4 ^ k * (D (2 * k) : ℝ)
def e1 (k : ℕ) : ℝ := (r_int k : ℝ) * l1 - P1_int k
def e2 (k : ℕ) : ℝ := (r_int k : ℝ) * l2 - P2_int k
theorem D_scale_pos (k : ℕ) : 0 < D_scale k := by
  unfold D_scale
  have : 0 < D (2 * k) := D_pos (2 * k)
  positivity
theorem e1_eq (k : ℕ) : e1 k = D_scale k * J1 k := by
  unfold e1 r_int l1 D_scale J1
  have hint := integral_seventy_mul_F k (C := 40) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_const_mul] at hint
  have hlog : (40 : ℝ) / (70 - 40) = 4 / 3 := by norm_num
  rw [hlog] at hint
  have hP1 := P1_int_eq k
  push_cast
  linear_combination (4 : ℝ) ^ k * (D (2 * k) : ℝ) * hint.symm + hP1
theorem e2_eq (k : ℕ) : e2 k = D_scale k * J2 k := by
  unfold e2 r_int l2 D_scale J2
  have hint := integral_seventy_mul_F k (C := 42) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_const_mul] at hint
  have hlog : (42 : ℝ) / (70 - 42) = 3 / 2 := by norm_num
  rw [hlog] at hint
  have hP2 := P2_int_eq k
  push_cast
  linear_combination (4 : ℝ) ^ k * (D (2 * k) : ℝ) * hint.symm + hP2
theorem smallness_bound (m : ℕ) :
    |e1 (2 * m + 1)| + |e2 (2 * m + 1)| ≤ 2 ^ 72 * (1 / 2 : ℝ) ^ m := by
  set k := 2 * m + 1
  have hk : Odd k := ⟨m, rfl⟩
  rw [e1_eq, e2_eq, abs_mul, abs_mul, abs_of_pos (D_scale_pos k), ← mul_add]
  have hJ1_pos := J1_pos k
  have hJ1_up := J1_upper k
  have hJ12 := J1_sub_J2_bounds hk
  have hJ1_abs : |J1 k| = J1 k := abs_of_pos hJ1_pos
  have hJ2_abs : |J2 k| ≤ J1 k + (J1 k - J2 k) := by
    have : J2 k = J1 k - (J1 k - J2 k) := by ring
    conv_lhs => rw [this]
    calc |J1 k - (J1 k - J2 k)| ≤ |J1 k| + |J1 k - J2 k| := abs_sub _ _
      _ = J1 k + (J1 k - J2 k) := by rw [hJ1_abs, abs_of_nonneg hJ12.1]
  have hJ_sum : |J1 k| + |J2 k| ≤ (1 / 70 : ℝ) * (1 / 200 : ℝ) ^ k := by
    have : (2 / 240 + 1 / 588 : ℝ) ≤ 1 / 70 := by norm_num
    have : (0 : ℝ) ≤ (1 / 200 : ℝ) ^ k := by positivity
    nlinarith
  have hD_le : (D (2 * k) : ℝ) ≤ 2 ^ 72 * 32 ^ k := by exact_mod_cast D_two_mul_le k
  have hscale : D_scale k * (|J1 k| + |J2 k|) ≤ 2 ^ 72 * (16 / 25 : ℝ) ^ k := by
    unfold D_scale
    calc 70 * 4 ^ k * (D (2 * k) : ℝ) * (|J1 k| + |J2 k|)
        ≤ 70 * 4 ^ k * (2 ^ 72 * 32 ^ k) * ((1 / 70 : ℝ) * (1 / 200 : ℝ) ^ k) := by
          refine mul_le_mul ?_ hJ_sum (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hD_le (by positivity)
      _ = 2 ^ 72 * ((4 : ℝ) * 32 * (1 / 200)) ^ k := by
          rw [mul_pow, mul_pow]
          ring
      _ = 2 ^ 72 * (16 / 25 : ℝ) ^ k := by norm_num
  refine hscale.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (16 / 25 : ℝ) ^ (2 * m + 1) ≤ (1 / 2 : ℝ) ^ m
  rw [pow_succ, pow_mul]
  have h1 : ((16 / 25 : ℝ) ^ 2) ^ m ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) (by norm_num) m
  have h2 : (16 / 25 : ℝ) ≤ 1 := by norm_num
  calc ((16 / 25 : ℝ) ^ 2) ^ m * (16 / 25)
      ≤ ((16 / 25 : ℝ) ^ 2) ^ m * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ m := by linarith
theorem measure_step_bound (m : ℕ) :
    (1 / 2 : ℝ) ^ (24 * (2 * m + 1) + 7) ≤
      (2 / 9 : ℝ) * D_scale (2 * m + 1) * J1 (2 * m + 1) / (|(r_int (2 * m + 1) : ℝ)| + 1) := by
  set k := 2 * m + 1
  have hD_pos : (1 : ℝ) ≤ D (2 * k) := by exact_mod_cast D_pos (2 * k)
  have h4D_pos : (1 : ℝ) ≤ 4 ^ k * (D (2 * k) : ℝ) := by
    have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have h21720_pos : (1 : ℝ) ≤ (21720 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hr_abs : |(r_int k : ℝ)| + 1 ≤ 3 * (4 ^ k * (D (2 * k) : ℝ)) * (21720 : ℝ) ^ k := by
    unfold r_int
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k * (D (2 * k) : ℝ))]
    have hcoeff : |((Uhat k).coeff (2 * k) : ℝ)| ≤ 2 * (21720 : ℝ) ^ k := by
      exact_mod_cast Uhat_top_coeff_abs_le k
    have h1 : (1 : ℝ) ≤ (4 ^ k * (D (2 * k) : ℝ)) * (21720 : ℝ) ^ k :=
      one_le_mul_of_one_le_of_one_le h4D_pos h21720_pos
    nlinarith
  have hnum : (8 / 315 : ℝ) * (4 ^ k * (D (2 * k) : ℝ)) * (1 / 500 : ℝ) ^ k ≤
      (2 / 9 : ℝ) * D_scale k * J1 k := by
    unfold D_scale
    have hJ1 := J1_lower k
    have : (0 : ℝ) ≤ 4 ^ k * (D (2 * k) : ℝ) := by positivity
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc (1 / 2 : ℝ) ^ (24 * k + 7) * (|(r_int k : ℝ)| + 1)
      ≤ (1 / 2 : ℝ) ^ (24 * k + 7) * (3 * (4 ^ k * (D (2 * k) : ℝ)) * (21720 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hr_abs (by positivity)
    _ = 3 * (1 / 2 : ℝ) ^ 7 * (4 ^ k * (D (2 * k) : ℝ)) *
          ((1 / 2 : ℝ) ^ 24 * 21720) ^ k := by
        rw [pow_add, pow_mul, mul_pow]
        ring
    _ ≤ (8 / 315 : ℝ) * (4 ^ k * (D (2 * k) : ℝ)) * (1 / 500 : ℝ) ^ k := by
        have hconst : 3 * (1 / 2 : ℝ) ^ 7 ≤ 8 / 315 := by norm_num
        have hpow : ((1 / 2 : ℝ) ^ 24 * 21720) ^ k ≤ (1 / 500 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by norm_num) k
        refine mul_le_mul ?_ hpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ ≤ (2 / 9 : ℝ) * D_scale k * J1 k := hnum
theorem measure_bound (K L m : ℕ)
    (h0 : 0 < ((K : ℝ) + L) * Real.log 2 - K * Real.log 3)
    (h1 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < (K : ℝ) / 4)
    (hsmall : (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m) ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ (24 * (2 * m + 1) + 7) ≤ ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 := by
  rcases L_pos_and_lt_K h0 h1 with ⟨hL1, hLK⟩
  rw [lambda_eq] at h0 ⊢
  set k := 2 * m + 1
  have hk : Odd k := ⟨m, rfl⟩
  have hsmall' : (K : ℝ) * (|e1 k| + |e2 k|) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (smallness_bound m) (Nat.cast_nonneg K)).trans hsmall
  have hbad := bad_case_bound hL1 hLK (D_scale_pos k) (J1_pos k)
    (by linarith [(J1_sub_J2_bounds hk).1]) (e1_eq k) (e2_eq k) h0 hsmall'
  exact (measure_step_bound m).trans hbad
end
end CollatzMCycles.Diophantine
end

-- Exclusion beyond the bootstrap threshold (CollatzMCycles/Diophantine/Terminal.lean).
section
namespace CollatzMCycles.Diophantine
theorem lin_le_two_pow (d : ℕ) : 48 * d + 7911 ≤ 4194304 * 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]
    omega
theorem log_K_ge_90 {K : ℕ} (hK : 2438425051595107335801557824 ≤ K) :
    90 ≤ Nat.log 2 K := by
  apply Nat.le_log_of_pow_le (by norm_num)
  omega
theorem exp_bound_of_ge_Ktop {K : ℕ} (hK : 2438425051595107335801557824 ≤ K) :
    (24 * (2 * (Nat.log 2 K + 74) + 1) + 15) * 2 ^ 68 ≤ K := by
  set b := Nat.log 2 K
  have hb : 90 ≤ b := log_K_ge_90 hK
  have h1 := lin_le_two_pow (b - 90)
  have h2 : 24 * (2 * (b + 74) + 1) + 15 = 48 * (b - 90) + 7911 := by omega
  have h3 : 4194304 * 2 ^ (b - 90) * 2 ^ 68 = 2 ^ b := by
    rw [show (4194304 : ℕ) = 2 ^ 22 by norm_num, ← pow_add, ← pow_add,
      show 22 + (b - 90) + 68 = b by omega]
  calc (24 * (2 * (b + 74) + 1) + 15) * 2 ^ 68
      = (48 * (b - 90) + 7911) * 2 ^ 68 := by rw [h2]
    _ ≤ (4194304 * 2 ^ (b - 90)) * 2 ^ 68 := Nat.mul_le_mul_right _ h1
    _ = 2 ^ b := h3
    _ ≤ K := Nat.pow_log_le_self 2 (by omega)
theorem pow_half_shift (N : ℕ) : (1 / 2 : ℝ) ^ N = 128 * (1 / 2 : ℝ) ^ (N + 7) := by
  rw [pow_add]
  ring
set_option maxRecDepth 10000 in
theorem terminal (K L : ℕ) (hK : 2438425051595107335801557824 ≤ K)
    (h0 : 0 < ((K : ℝ) + L) * Real.log 2 - K * Real.log 3)
    (h1 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 <
      100 * (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68)) :
    False := by
  set b := Nat.log 2 K
  set m := b + 74
  set k := 2 * m + 1
  have hK_lt : K < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hK_lt.le
  have hsmall : (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m) ≤ 1 / 2 := by
    calc (K : ℝ) * (2 ^ 72 * (1 / 2 : ℝ) ^ m)
        ≤ (2 : ℝ) ^ (b + 1) * (2 ^ 72 * (1 / 2 : ℝ) ^ ((b + 1) + 72 + 1)) := by
          have hm : m = (b + 1) + 72 + 1 := by omega
          rw [hm]
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = ((2 : ℝ) * (1 / 2)) ^ (b + 1) * ((2 : ℝ) * (1 / 2)) ^ 72 * (1 / 2) := by
          rw [pow_add, pow_add, mul_pow, mul_pow]
          ring
      _ = 1 / 2 := by norm_num
  have hexp_nat : ((24 * k + 14 + 1 : ℕ) : ℝ) * 2 ^ 68 ≤ K := by
    exact_mod_cast exp_bound_of_ge_Ktop hK
  have hexp_le : 1 - (K : ℝ) / 2 ^ 68 ≤ -((24 * k + 14 : ℕ) : ℝ) := by
    push_cast at hexp_nat ⊢
    linarith only [hexp_nat]
  have hrpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68) ≤ (1 / 2 : ℝ) ^ (24 * k + 14) := by
    calc (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68)
        ≤ (2 : ℝ) ^ (-((24 * k + 14 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ (24 * k + 14))⁻¹ := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      _ = (1 / 2 : ℝ) ^ (24 * k + 14) := by rw [one_div, inv_pow]
  have hk_eq : 2 * m + 1 = k := rfl
  clear_value k
  clear_value m
  clear_value b
  have hupper : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < (1 / 2 : ℝ) ^ (24 * k + 7) := by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (24 * k + 14) := by positivity
    have h128 : (1 / 2 : ℝ) ^ (24 * k + 7) = 128 * (1 / 2 : ℝ) ^ (24 * k + 14) :=
      pow_half_shift (24 * k + 7)
    calc ((K : ℝ) + L) * Real.log 2 - K * Real.log 3
        < 100 * (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68) := h1
      _ ≤ 100 * (1 / 2 : ℝ) ^ (24 * k + 14) :=
          mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ < 128 * (1 / 2 : ℝ) ^ (24 * k + 14) :=
          mul_lt_mul_of_pos_right (show (100 : ℝ) < 128 by norm_num) hpow_pos
      _ = (1 / 2 : ℝ) ^ (24 * k + 7) := h128.symm
  have h1_lt_K4 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < (K : ℝ) / 4 := by
    have hpow_le_one : (1 / 2 : ℝ) ^ (24 * k + 7) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    have hK_real : (1 : ℝ) < (K : ℝ) / 4 := by
      have h4 : (4 : ℝ) < K := by exact_mod_cast (by omega : 4 < K)
      linarith only [h4]
    exact (hupper.trans_le hpow_le_one).trans hK_real
  have hlower := measure_bound K L m h0 h1_lt_K4 hsmall
  rw [hk_eq] at hlower
  exact hupper.not_ge hlower
end CollatzMCycles.Diophantine
end

-- Exclusion of cycles with at most 91 local minima (CollatzMCycles/Le91.lean).
section
namespace CollatzMCycles
open Finset
open LogBounds (δ)
def Terminal : Prop :=
  ∀ K L : ℕ, Ktop ≤ K →
    0 < ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 →
    ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < 100 * (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68) → False
theorem ofNat_val {m : ℕ} [NeZero m] (j : Fin m) : Fin.ofNat m (j : ℕ) = j :=
  Fin.ofNat_val_eq_self j
theorem sum_range_rotate {m : ℕ} [NeZero m] (k : Fin m → ℕ) (j : Fin m) :
    ∑ u ∈ range m, k (j + Fin.ofNat m u) = ∑ i, k i := by
  rw [← Fin.sum_univ_eq_sum_range (fun u => k (j + Fin.ofNat m u)) m]
  simp only [ofNat_val]
  exact Equiv.sum_comp (Equiv.addLeft j) k
theorem mcycle_false_of_terminal (hT : Terminal) {m : ℕ} [NeZero m] (hm91 : m ≤ 91)
    (D : MCycleData m)
    (hraney : ∀ t : ℕ, 1 ≤ t → t ≤ m →
      t * D.K ≤ m * ∑ u ∈ range t, D.k (Fin.ofNat m (m - t + u))) : False := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨g0, g1⟩ := D.cycle_product
  obtain ⟨h0, h1⟩ := D.cycle_product_delta
  have h0' : 0 < ((D.K + D.L : ℕ) : ℝ) - D.K * δ := by push_cast; exact h0
  have h1' : ((D.K + D.L : ℕ) : ℝ) - D.K * δ < (∑ j, 1 / (D.nmin j : ℝ)) / Real.log 2 := by
    push_cast; exact h1
  have hK1 : 1 ≤ D.K := by
    have : D.k ⟨0, hm⟩ ≤ D.K :=
      single_le_sum (f := D.k) (fun j _ => Nat.zero_le _) (mem_univ _)
    have := D.k_pos ⟨0, hm⟩
    omega
  let S : Fin m → ℕ := fun j => ∑ u ∈ range (m - j), D.k (j + Fin.ofNat m u)
  have hS : ∀ j : Fin m, (m - j) * D.K ≤ m * S j := by
    intro j
    have h := hraney (m - j) (by omega) (by omega)
    have hj : m - (m - j) = j := by omega
    simp only [hj, ← Telescopic.ofNat_add_ofNat, ofNat_val] at h
    exact h
  have htel : ∀ j : Fin m,
      (δ - 1) * S j / (δ ^ (m - j) - 1) ≤ Real.logb 2 ((D.nmin j : ℝ) + 1) := by
    intro j
    have h := D.closed_form (t := m - j) (by omega) j
    simp only [S]
    push_cast
    exact h
  have hKtop : Ktop ≤ D.K :=
    chain_bound hm (WitnessData.chain m) (WitnessData.chains_ok m (by omega) hm) D.K D.L hK1
      D.nmin S D.nmin_gt hS htel h0' h1'
  have hfull : ∀ j, (δ - 1) * D.K / (δ ^ m - 1) ≤ Real.logb 2 ((D.nmin j : ℝ) + 1) := by
    intro j
    have h := D.closed_form (t := m) hm j
    have hrot : (∑ u ∈ range m, (D.k (j + Fin.ofNat m u) : ℝ)) = D.K := by
      exact_mod_cast sum_range_rotate D.k j
    rwa [hrot] at h
  have hsum := terminal_sum_bound hm (by omega) D.K hKtop D.nmin D.nmin_pos hfull
  exact hT D.K D.L hKtop g0 (lt_of_lt_of_le g1 hsum)
theorem not_isMCycle_of_le_91_of_terminal (hB : ∀ k : ℕ, 0 < k → k ≤ (704 * 2 ^ 60) → ∃ s, collatzStep^[s] k = 1) (hT : Terminal) (m n : ℕ) (hm : m ≤ 91)
    (hn : 2 < n) : ¬ IsMCycle m n := by
  intro h
  have : NeZero m := ⟨IsMCycle.ne_zero h⟩
  obtain ⟨D⟩ := IsMCycle.nonempty_mCycleData hB h hn
  obtain ⟨D', -, -, -, hraney⟩ := D.exists_raney
  exact mcycle_false_of_terminal hT hm D' hraney
theorem terminal_holds : Terminal := fun K L hK h0 h1 => Diophantine.terminal K L hK h0 h1
theorem not_isMCycle_of_le_91_of_barina (hB : ∀ k : ℕ, 0 < k → k ≤ (704 * 2 ^ 60) → ∃ s, collatzStep^[s] k = 1) (m n : ℕ) (hm : m ≤ 91) (hn : 2 < n) :
    ¬ IsMCycle m n :=
  not_isMCycle_of_le_91_of_terminal hB terminal_holds m n hm hn
end CollatzMCycles
end

end Collatz.P.S0020Aux

namespace Collatz.P.S0020Aux
theorem shortcut_eq_T : collatzShortcut = T := by
  funext n
  simp only [collatzShortcut, T, Nat.even_iff]
private theorem ordinary_reaches_shortcut (n : ℕ) :
    ∃ k, collatzStep^[k] n = collatzShortcut n := by
  by_cases h : Even n
  · exact ⟨1, by simp [collatzStep, collatzShortcut, h]⟩
  · have he : Even (3 * n + 1) := by
      rw [Nat.even_iff] at h ⊢
      omega
    refine ⟨2, ?_⟩
    change collatzStep (collatzStep n) = collatzShortcut n
    simp [collatzStep, collatzShortcut, h, he]
private theorem ordinary_reaches_iterate (n j : ℕ) :
    ∃ k, collatzStep^[k] n = collatzShortcut^[j] n := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨s, hs⟩ := ordinary_reaches_shortcut (collatzShortcut^[j] n)
    refine ⟨s + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hs, Function.iterate_succ_apply']
theorem verify_ordinary {B : ℕ} (h : VerifiedUpTo B) :
    ∀ n : ℕ, 0 < n → n ≤ B → ∃ k, collatzStep^[k] n = 1 := by
  intro n hn hb
  obtain ⟨j, hj⟩ := h n hn hb
  obtain ⟨k, hk⟩ := ordinary_reaches_iterate n j
  rw [shortcut_eq_T, hj] at hk
  exact ⟨k, hk⟩
private theorem orbit_nodup_of_least_period {x q : ℕ}
    (hper : collatzShortcut^[q] x = x)
    (hmin : ∀ k, 0 < k → collatzShortcut^[k] x = x → q ≤ k) :
    ((List.range q).map (collatzShortcut^[·] x)).Nodup := by
  apply CollatzMCycles.nodup_of_iterate_injOn
  have no_repeat (a b : ℕ) (ha : a < b) (hb : b < q)
      (hab : collatzShortcut^[a] x = collatzShortcut^[b] x) : False := by
    have hshort : collatzShortcut^[q - b + a] x = x := by
      rw [Function.iterate_add_apply, hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hb.le, hper]
    have := hmin (q - b + a) (by omega) hshort
    omega
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact (no_repeat i j h hj hij).elim
  · rfl
  · exact (no_repeat j i h hi hij.symm).elim
private theorem minima_filter_eq (x p : ℕ) (hx : 0 < x) :
    ((Finset.range p).filter fun i =>
      collatzShortcut^[i + 1] x < collatzShortcut^[i] x ∧
      collatzShortcut^[i + 1] x < collatzShortcut^[i + 2] x) =
    ((Finset.range p).filter fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1) := by
  apply Finset.filter_congr
  intro i _
  rw [CollatzMCycles.localMin_iff hx i, shortcut_eq_T, Nat.even_iff, Nat.odd_iff]
theorem from_mcycle_exclusion
    (hcore : (∀ n : ℕ, 0 < n → n ≤ 704 * 2 ^ 60 → ∃ k, collatzStep^[k] n = 1) →
      ∀ m n : ℕ, m ≤ 91 → 2 < n → ¬ IsMCycle m n) : Collatz.S.S0020 := by
  intro hV x p hx hp hper
  have hex : ∃ k : ℕ, 0 < k ∧ collatzShortcut^[k] x = x :=
    ⟨p, hp, by simpa only [shortcut_eq_T] using hper⟩
  classical
  let q := Nat.find hex
  obtain ⟨hq, hqper⟩ : 0 < q ∧ collatzShortcut^[q] x = x := Nat.find_spec hex
  have hqp : q ≤ p := Nat.find_min' hex ⟨hp, by simpa only [shortcut_eq_T] using hper⟩
  have hnodup := orbit_nodup_of_least_period hqper
    (fun k hk hkper => Nat.find_min' hex ⟨hk, hkper⟩)
  let isMin (i : ℕ) : Prop := T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1
  let m := ((Finset.range q).filter isMin).card
  have hcycle : IsMCycle m x := by
    refine ⟨by omega, q, hq, hqper, hnodup, ?_⟩
    rw [minima_filter_eq x q (by omega)]
  have hm : 92 ≤ m := by
    by_contra! hm
    exact (hcore (verify_ordinary hV) m x (by omega) (by omega)) hcycle
  have hsub : (Finset.range q).filter isMin ⊆ (Finset.range p).filter isMin :=
    Finset.filter_subset_filter _ (Finset.range_mono hqp)
  exact hm.trans (Finset.card_le_card hsub)
end Collatz.P.S0020Aux

theorem Collatz.P.S0020 : Collatz.S.S0020 :=
  Collatz.P.S0020Aux.from_mcycle_exclusion
    Collatz.P.S0020Aux.CollatzMCycles.not_isMCycle_of_le_91_of_barina
