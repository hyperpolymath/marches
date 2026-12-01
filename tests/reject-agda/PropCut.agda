{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- Expected rejection: without K, prefix-closure needs cut membership to be
-- a proposition (residual R5). Lean's `composeCut_trace_reflect_of` closes
-- its empty-trace case with `.nil`, because two proofs `hp` and `hq` that a
-- region lies in the cut are equal by definition in `Prop`. Here they are
-- not, so the same step, from `((r , hp) , x)` to `((r , hq) , x)` with no
-- labels, must be refused. This pins that the `IsProp` hypothesis of
-- `Marches.Cut.composeCut-trace-reflect-of` is not decoration.
-- expect: hp != hq
module PropCut where

open import Marches.Prelude
open import Marches.Digraph
open import Marches.Reassembly
open import Marches.Cut

module _ (S : DiscSys) (hset : IsSet (DiscSys.R S)) (hacyc : Acyclic (DiscSys.E S))
         (C : Cut (DiscSys.E S)) (hsetC : IsSet (Σ (DiscSys.R S) (mem C))) where

  empty-reflect : ∀ r (hp hq : mem C r) (x : Discipline.Pos (DiscSys.D S r)) →
    Trace (compose (restrict S C) hsetC (restrict-acyclic S hacyc C)) ((r , hp) , x) [] ((r , hq) , x)
  empty-reflect r hp hq x = nil
