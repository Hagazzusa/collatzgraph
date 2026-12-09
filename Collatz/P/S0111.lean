import Collatz.S.S0111
import Collatz.P.S0121
import Collatz.P.S0070

theorem Collatz.P.S0111 : Collatz.S.S0111 :=
  fun h108 _ => Collatz.P.S0121 Collatz.P.S0070 h108
