import MobiusHeisenberg.Defs
import MobiusHeisenberg.External
import MobiusHeisenberg.Lemma4.Mertens
import MobiusHeisenberg.Lemma4.MertensTheorems.MertensProof


section

namespace MobiusHeisenberg

namespace ShortInterval.Mertens

open Finset

open scoped Nat

/-- Mertens′ second theorem with error `7/log m` for `2 ≤ m ≤ n`. -/
theorem abs_s_sub_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    |s m n - (Real.log (Real.log n) - Real.log (Real.log m))| ≤ 7 / Real.log m := by
  exact s_error_bound hm hmn

end ShortInterval.Mertens

end MobiusHeisenberg

end
