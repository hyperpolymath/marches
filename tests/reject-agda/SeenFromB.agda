{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- Expected rejection: under the collapsing crossing the B side cannot see
-- what an A-word carried. `collapse₁` runs the A-word `[1]` (cost 0 → 2),
-- crosses by `τ _ = 0`, and runs the B-word `[0]` to cost 1, the same end as
-- `collapse₀` with the A-word `[0]`. Claiming that it ends at cost 3, where
-- the identity crossing puts it (2 crosses intact, then 2 + 1), must be
-- refused. Only the fibre
-- (`InterfaceFibre.carried`) keeps the two A-words apart. This pins that
-- `ProvenanceExhibit.zero-forgets` and `zero-fibre-distinguishes` describe
-- a real collapse.
-- expect: 1 != 3 of type ℕ
module SeenFromB where

open import Marches.Prelude
open import Marches.Tropical
open import Marches.Provenance
import Marches.Compose as C2
open C2 using (inA; inB; la; lb; cross; nil; cons)

seen : C2.Trace TropicalNat TropicalNat ProvenanceExhibit.zeroI (inA 0) (la 1 ∷ cross ∷ lb 0 ∷ []) (inB 3)
seen = cons la (cons cross (cons lb nil))
