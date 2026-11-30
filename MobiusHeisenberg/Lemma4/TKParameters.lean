import MobiusHeisenberg.External.MRSTT

import Mathlib

import MobiusHeisenberg.Lemma4.TuranKubilius

import MobiusHeisenberg.Lemma4.MertensTheorems

namespace MobiusHeisenberg

namespace ShortInterval.Weight

open Finset

open scoped ArithmeticFunction.Moebius

lemma y0_primes_between (y w : ℝ) : prime_reciprocal_sum (primes_between y w) = MobiusHeisenberg.ShortInterval.Mertens.s ⌊y⌋₊ ⌊w⌋₊ := rfl

end ShortInterval.Weight

end MobiusHeisenberg
