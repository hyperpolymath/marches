{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- Expected rejection: crossing a cut needs the acyclicity hypothesis. On a
-- one-region graph with a self-loop, `path-back-crosses-no-cut` shows that
-- the loop crosses no cut, so if `edge-crosses-past` held there it would
-- prove `⊥` (`boom`). `edge-crosses-past` asks for an acyclicity proof,
-- and the file must be refused where it is used without one. If
-- `edge-crosses-past` stopped asking for `Acyclic`, this file would check
-- and prove `⊥`, and the gate would fail. This pins that `Acyclic` is
-- load-bearing in `Marches.Cut.edge-crosses-past`.
-- expect: ⊤ !=< (v : ⊤) → ¬ RPath loop v v
module SelfLoopCrossing where

open import Marches.Prelude
open import Marches.Digraph
open import Marches.Cut

loop : ⊤ → ⊤ → Set
loop _ _ = ⊤

crosses : ∀ {r r'} (e : loop r r') → Crosses (past r) r r'
crosses = edge-crosses-past {E = loop}

boom : ⊥
boom = path-back-crosses-no-cut (single tt) (past tt) (crosses tt)
