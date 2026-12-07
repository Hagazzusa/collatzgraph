import Collatz.S.S0082

theorem Collatz.P.S0082 : Collatz.S.S0082 := by
  intro h n j hn hgap hreturn
  obtain ⟨i, hi, hodd, hsmall⟩ := h n j hn hgap hreturn
  exact ⟨i, hi, hodd, Or.inl hsmall⟩
