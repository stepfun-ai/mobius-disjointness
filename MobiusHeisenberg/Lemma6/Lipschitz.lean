import Mathlib

import MobiusHeisenberg.Defs

import MobiusHeisenberg.Lemma6.Algebra

import MobiusHeisenberg.Lemma6.Bounds

namespace MobiusHeisenberg

namespace Heisenberg.RationalPeriod

structure Construction.MetricAction {Y : Type*} [PseudoMetricSpace Y] (act : Y → MobiusHeisenberg.Heisenberg.Group → Y) (cN cR : ℝ) :
    Prop where
  cN_nonneg : 0 ≤ cN
  cR_nonneg : 0 ≤ cR
  act_one : ∀ y, act y 1 = y
  act_mul : ∀ y g h, act (act y g) h = act y (g * h)
  dist_act_le : ∀ y b, dist y (act y b) ≤ cN * Construction.group_norm b
  dist_act_act_le : ∀ y y' b, dist (act y b) (act y' b) ≤ cR * (1 + |b.x| + |b.y|) * dist y y'

end Heisenberg.RationalPeriod

end MobiusHeisenberg
