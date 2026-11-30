import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma6.Algebra

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod.Construction

def group_norm (g : MobiusHeisenberg.Heisenberg.Group) : ℝ := |g.x| + |g.y| + |g.z|

structure HorizontalBoundedLipschitz (f : ℝ → MobiusHeisenberg.Heisenberg.Group) (B L B₂ L₂ : ℝ) : Prop where
  bdx : ∀ t, |(f t).x| ≤ B
  bdy : ∀ t, |(f t).y| ≤ B
  bdz : ∀ t, |(f t).z| ≤ B₂
  lipx : ∀ t t', |(f t).x - (f t').x| ≤ L * |t - t'|
  lipy : ∀ t t', |(f t).y - (f t').y| ≤ L * |t - t'|
  lipz : ∀ t t', |(f t).z - (f t').z| ≤ L₂ * |t - t'|

end Heisenberg.RationalPeriod.Construction

end MobiusHeisenberg
