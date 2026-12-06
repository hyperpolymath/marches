{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- Expected rejection: a label always carries a non-unit grade, because its
-- cost is `w + 1`. Claiming that a weight-0 label carries the unit `0` must
-- be refused. If the `+ 1` were removed from `TropicalProvenance.cost`, this
-- file would check and the gate would fail (and `carried-cons-ne-one` would
-- no longer hold). This pins that the cost is load-bearing in provenance's
-- strict inflation.
-- expect: 1 != 0 of type ℕ
module ZeroCost where

open import Marches.Prelude
open import Marches.Provenance

free : TropicalProvenance.carried (0 ∷ []) ≡ 0
free = refl
