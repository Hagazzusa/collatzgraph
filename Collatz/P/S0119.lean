import Collatz.S.S0119

namespace Collatz.P

theorem S0119 : Collatz.S.S0119 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n k hn hcoef horbit
  exact hC n k (by omega) hcoef (horbit k le_rfl)

end Collatz.P
