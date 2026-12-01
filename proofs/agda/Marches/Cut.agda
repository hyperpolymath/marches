{-# OPTIONS --safe --without-K --cubical-compatible #-}
{-
  Marches — cuts of the region DAG (Agda source of `Marches/Cut.lean`,
  rung 3).

  A cut is a set of regions closed under DAG predecessors: if a region is in
  the cut, so is every region that can cross into it. Being a cut needs no
  acyclicity; crossing one does (`edge-crosses-past`). Every crossing in a
  well-typed composite trace crosses a cut that holds the trace's start and
  not its end, a trace that has left a cut never re-enters it, and
  `compose` restricted to a cut prefix is a discipline whose traces are
  exactly the composite traces that end in the prefix.

  Without K, two hypotheses are explicit here that Lean does not need
  (residual R5 in `docs/agda-lean-correspondence.adoc`): every theorem about
  a composed system takes `IsSet` of its region index, as `compose` does,
  and the prefix-closure theorems take that the cut's membership is a
  proposition, which Lean's `Prop` gives by definition.

  Provenance. choreographic-types proves the cut side for global
  choreographies in Agda (`Choreographic.Global.Cut`, `KCut.proj-cut`,
  `KCut.cut-projectable`). The relation between those names and these is a
  table, not a link (docs/kcut-correspondence.adoc). Nothing here imports or
  re-declares them.

  Delimitation: prefix-closure and loop-freedom of the typed judgment are
  not protocol convergence; agda-routing owns that ground (LIMITATIONS.adoc).
-}
module Marches.Cut where

open import Marches.Prelude
open import Marches.Basic using (PathAlgebra)
open import Marches.Digraph
open import Marches.Tropical
open import Marches.Reassembly
import Marches.Compose as C2

------------------------------------------------------------------------
-- Cuts (Lean namespace `Cut`)

-- A cut of a region graph `E`: a set of regions closed under predecessors.
record Cut {R : Set} (E : R → R → Set) : Set₁ where
  field
    mem    : R → Set
    closed : ∀ {r r'} → E r r' → mem r' → mem r

open Cut public

module _ {R : Set} {E : R → R → Set} where

  -- An edge `r → r'` crosses the cut `C` when it leaves it.
  Crosses : Cut E → R → R → Set
  Crosses C r r' = mem C r × ¬ mem C r'

  -- Closure lifts from edges to paths.
  closed-path : (C : Cut E) → ∀ {r r'} → RPath E r r' → mem C r' → mem C r
  closed-path C (single e)  = closed C e
  closed-path C (cons e p) hm = closed C e (closed-path C p hm)

  -- The principal cut below `r`: `r` and every region with a path to it.
  past : R → Cut E
  past r = record { mem = λ x → (x ≡ r) ⊎ RPath E x r ; closed = cl }
    where
      cl : ∀ {x y} → E x y → (y ≡ r) ⊎ RPath E y r → (x ≡ r) ⊎ RPath E x r
      cl e (inj₁ refl) = inj₂ (single e)
      cl e (inj₂ p)    = inj₂ (cons e p)

  -- In an acyclic graph every edge crosses the principal cut of its source.
  edge-crosses-past : Acyclic E → ∀ {r r'} (e : E r r') → Crosses (past r) r r'
  edge-crosses-past hacyc {r} {r'} e = inj₁ refl , out
    where
      out : ¬ ((r' ≡ r) ⊎ RPath E r' r)
      out (inj₁ refl) = hacyc r' (single e)
      out (inj₂ p)    = hacyc r (cons e p)

  -- Negative: if `r'` reaches back to `r`, no cut separates them.
  path-back-crosses-no-cut : ∀ {r r'} → RPath E r' r → (C : Cut E) → ¬ Crosses C r r'
  path-back-crosses-no-cut p C (h , hn) = hn (closed-path C p h)

------------------------------------------------------------------------
-- Traces of a discipline, split at a label (Lean `Discipline.trace_split`)

trace-split : (D : Discipline) → ∀ {p ls q} → Trace D p ls q →
  ∀ {l} → l ∈ ls →
  Σ (List (Discipline.Lab D)) λ ls₁ → Σ (List (Discipline.Lab D)) λ ls₂ →
  Σ (Discipline.Pos D) λ m → Σ (Discipline.Pos D) λ m' →
    (ls ≡ ls₁ ++ (l ∷ ls₂)) × Trace D p ls₁ m × Discipline.Step D l m m' × Trace D m' ls₂ q
trace-split D nil ()
trace-split D (cons {p} {q₀} {ls = ls} hs ht) head = [] , ls , p , q₀ , refl , nil , hs , ht
trace-split D (cons {l = l₀} hs ht) (tail hl) with trace-split D ht hl
... | ls₁ , ls₂ , m , m' , he , h₁ , hm , h₂ =
  (l₀ ∷ ls₁) , ls₂ , m , m' , cong (l₀ ∷_) he , cons hs h₁ , hm , h₂

------------------------------------------------------------------------
-- Cuts of a composed region DAG (Lean namespace `DiscSys`)

module CompositeCut (S : DiscSys) where
  open DiscSys S using (R; E)

  private
    Comp : IsSet R → Acyclic E → Discipline
    Comp hset hacyc = compose S hset hacyc

  -- One composite step stays in its region or crosses one DAG edge.
  step-region : ∀ {l p q} → CStep S l p q → (proj₁ p ≡ proj₁ q) ⊎ E (proj₁ p) (proj₁ q)
  step-region (sloc _)   = inj₁ refl
  step-region (scross e) = inj₂ e

  -- A crossing step leaves exactly the edge's source for its target.
  cross-step-regions : ∀ {r r'} {e : E r r'} {m m'} →
    CStep S (cross r r' e) m m' → (proj₁ m ≡ r) × (proj₁ m' ≡ r')
  cross-step-regions (scross _) = refl , refl

  -- A trace ends in its start region or downstream of it.
  trace-region : (hset : IsSet R) (hacyc : Acyclic E) →
    ∀ {p ls q} → Trace (Comp hset hacyc) p ls q →
    (proj₁ p ≡ proj₁ q) ⊎ RPath E (proj₁ p) (proj₁ q)
  trace-region hset hacyc nil = inj₁ refl
  trace-region hset hacyc (cons hs ht) with step-region hs | trace-region hset hacyc ht
  ... | inj₁ h₁ | inj₁ h₂ = inj₁ (≡-trans h₁ h₂)
  ... | inj₁ h₁ | inj₂ p₂ = inj₂ (subst (λ z → RPath E z _) (sym h₁) p₂)
  ... | inj₂ e  | inj₁ h₂ = inj₂ (single (subst (E _) h₂ e))
  ... | inj₂ e  | inj₂ p₂ = inj₂ (cons e p₂)

  -- PREFIX: a trace ending inside a cut started inside it.
  trace-mem-back : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E) →
    ∀ {p ls q} → Trace (Comp hset hacyc) p ls q → mem C (proj₁ q) → mem C (proj₁ p)
  trace-mem-back hset hacyc C ht hq with trace-region hset hacyc ht
  ... | inj₁ h = subst (mem C) (sym h) hq
  ... | inj₂ p = closed-path C p hq

  -- `no-back-cross`, lifted from one interface to every cut of the DAG.
  no-reentry : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E) →
    ∀ {p ls q} → Trace (Comp hset hacyc) p ls q → ¬ mem C (proj₁ p) → ¬ mem C (proj₁ q)
  no-reentry hset hacyc C ht hp hq = hp (trace-mem-back hset hacyc C ht hq)

  -- A composite label lies inside a cut when it fires from a region of the
  -- cut and, if a crossing, lands in one.
  LabInside : Cut E → CLab S → Set
  LabInside C (loc r _)      = mem C r
  LabInside C (cross r r' _) = mem C r × mem C r'

  -- A trace ending inside a cut fires every one of its labels inside it.
  trace-inside : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E) →
    ∀ {p ls q} → Trace (Comp hset hacyc) p ls q → mem C (proj₁ q) →
    ∀ l → l ∈ ls → LabInside C l
  trace-inside hset hacyc C nil hq l ()
  trace-inside hset hacyc C (cons (sloc _) ht') hq _ head = trace-mem-back hset hacyc C ht' hq
  trace-inside hset hacyc C (cons (scross e) ht') hq _ head =
    closed C e (trace-mem-back hset hacyc C ht' hq) , trace-mem-back hset hacyc C ht' hq
  trace-inside hset hacyc C (cons hs ht') hq l (tail hl) = trace-inside hset hacyc C ht' hq l hl

  -- Every crossing in a well-typed composite trace crosses a cut (the
  -- principal cut of its source) that holds the trace's start and not its end.
  trace-cross-crosses-cut : (hset : IsSet R) (hacyc : Acyclic E) →
    ∀ {p ls q} → Trace (Comp hset hacyc) p ls q →
    ∀ {r r'} {e : E r r'} → cross r r' e ∈ ls →
    Σ (Cut E) λ C → Crosses C r r' × mem C (proj₁ p) × ¬ mem C (proj₁ q)
  trace-cross-crosses-cut hset hacyc {p} {q = q} ht {r} {r'} {e} hl
    with trace-split (Comp hset hacyc) ht hl
  ... | _ , _ , m , m' , _ , h₁ , hm , h₂ with cross-step-regions hm
  ... | hmr , hmr' = past r , hc , start (trace-region hset hacyc h₁) , end
    where
      hc : Crosses (past r) r r'
      hc = edge-crosses-past hacyc e

      start : (proj₁ p ≡ proj₁ m) ⊎ RPath E (proj₁ p) (proj₁ m) → mem (past r) (proj₁ p)
      start (inj₁ h)   = inj₁ (≡-trans h hmr)
      start (inj₂ pth) = inj₂ (subst (RPath E (proj₁ p)) hmr pth)

      end : ¬ mem (past r) (proj₁ q)
      end = no-reentry hset hacyc (past r) h₂
              (subst (λ z → ¬ mem (past r) z) (sym hmr') (proj₂ hc))

  ----------------------------------------------------------------------
  -- Prefix-closure: `compose` restricted to a cut is a discipline

  -- The system restricted to the regions of a cut.
  restrict : Cut E → DiscSys
  restrict C = record
    { R = Σ R (mem C)
    ; E = λ a b → E (proj₁ a) (proj₁ b)
    ; D = λ a → DiscSys.D S (proj₁ a)
    ; τ = λ e x → DiscSys.τ S e x
    }

  -- Paths in the restriction are paths in the system.
  restrict-path : (C : Cut E) → ∀ {a b} → RPath (DiscSys.E (restrict C)) a b →
    RPath E (proj₁ a) (proj₁ b)
  restrict-path C (single e) = single e
  restrict-path C (cons e p) = cons e (restrict-path C p)

  -- The restriction of an acyclic DAG is acyclic.
  restrict-acyclic : Acyclic E → (C : Cut E) → Acyclic (DiscSys.E (restrict C))
  restrict-acyclic hacyc C a h = hacyc (proj₁ a) (restrict-path C h)

  -- PREFIX-CLOSURE: `compose` restricted to a cut prefix is a `Discipline`.
  -- Its region index is a set when `R` is one and membership is a
  -- proposition (R5).
  composeCut : IsSet R → Acyclic E → (C : Cut E) → (∀ r → IsProp (mem C r)) → Discipline
  composeCut hset hacyc C hprop =
    compose (restrict C) (Σ-set hset hprop) (restrict-acyclic hacyc C)

  -- Positions and labels of the prefix, read in the whole system.
  posEmb : (C : Cut E) → CPos (restrict C) → CPos S
  posEmb C (a , x) = proj₁ a , x

  labEmb : (C : Cut E) → CLab (restrict C) → CLab S
  labEmb C (loc a l)      = loc (proj₁ a) l
  labEmb C (cross a b e)  = cross (proj₁ a) (proj₁ b) e

  step-embed : (C : Cut E) → ∀ {l p q} → CStep (restrict C) l p q →
    CStep S (labEmb C l) (posEmb C p) (posEmb C q)
  step-embed C (sloc hs)  = sloc hs
  step-embed C (scross e) = scross e

  -- Every trace of the prefix is a trace of the whole composite.
  composeCut-trace-embed : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E)
    (hprop : ∀ r → IsProp (mem C r)) →
    ∀ {p ls q} → Trace (composeCut hset hacyc C hprop) p ls q →
    Trace (Comp hset hacyc) (posEmb C p) (map (labEmb C) ls) (posEmb C q)
  composeCut-trace-embed hset hacyc C hprop nil = nil
  composeCut-trace-embed hset hacyc C hprop (cons hs ht) =
    cons (step-embed C hs) (composeCut-trace-embed hset hacyc C hprop ht)

  -- Conversely, every composite trace that starts and ends in the prefix is
  -- a trace of the prefix, label for label.
  composeCut-trace-reflect-of : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E)
    (hprop : ∀ r → IsProp (mem C r)) →
    ∀ {p ls q} → Trace (Comp hset hacyc) p ls q →
    (hp : mem C (proj₁ p)) (hq : mem C (proj₁ q)) →
    Σ (List (CLab (restrict C))) λ ls' → (map (labEmb C) ls' ≡ ls) ×
      Trace (composeCut hset hacyc C hprop) ((proj₁ p , hp) , proj₂ p) ls' ((proj₁ q , hq) , proj₂ q)
  composeCut-trace-reflect-of hset hacyc C hprop {p} nil hp hq =
    [] , refl ,
    subst (λ h → Trace (composeCut hset hacyc C hprop) ((proj₁ p , hp) , proj₂ p) [] ((proj₁ p , h) , proj₂ p))
          (hprop (proj₁ p) hp hq) nil
  composeCut-trace-reflect-of hset hacyc C hprop (cons (sloc {l = l} hl) ht') hp hq
    with composeCut-trace-reflect-of hset hacyc C hprop ht' hp hq
  ... | ls' , hmap , ht'' = (loc (_ , hp) l ∷ ls') , cong (loc _ l ∷_) hmap , cons (sloc hl) ht''
  composeCut-trace-reflect-of hset hacyc C hprop (cons (scross e) ht') hp hq
    with composeCut-trace-reflect-of hset hacyc C hprop ht' (trace-mem-back hset hacyc C ht' hq) hq
  ... | ls' , hmap , ht'' =
    (cross (_ , hp) (_ , trace-mem-back hset hacyc C ht' hq) e ∷ ls') ,
    cong (cross _ _ e ∷_) hmap , cons (scross e) ht''

  -- THE prefix-closure theorem: a composite trace that ends in a cut prefix
  -- is a trace of the prefix alone.
  composeCut-trace-reflect : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E)
    (hprop : ∀ r → IsProp (mem C r)) →
    ∀ {p ls q} (ht : Trace (Comp hset hacyc) p ls q) (hq : mem C (proj₁ q)) →
    Σ (List (CLab (restrict C))) λ ls' → (map (labEmb C) ls' ≡ ls) ×
      Trace (composeCut hset hacyc C hprop)
        ((proj₁ p , trace-mem-back hset hacyc C ht hq) , proj₂ p) ls' ((proj₁ q , hq) , proj₂ q)
  composeCut-trace-reflect hset hacyc C hprop ht hq =
    composeCut-trace-reflect-of hset hacyc C hprop ht (trace-mem-back hset hacyc C ht hq) hq

  -- The prefix has no well-typed loop: an instance of the generic theorem.
  composeCut-no-loop : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E)
    (hprop : ∀ r → IsProp (mem C r)) →
    ∀ {p ls} → Trace (composeCut hset hacyc C hprop) p ls p → ls ≡ []
  composeCut-no-loop hset hacyc C hprop ht = no-loop (composeCut hset hacyc C hprop) ht

open CompositeCut public

------------------------------------------------------------------------
-- The two-region interface of `Compose` as a cut crossing.
-- The interface `A → B` is the single edge of `boolUp` (false → true).

module TwoRegion where
  open C2 using (Pos; inA; inB; CLabel; Interface; la; lb; cross; nil; cons)

  -- The region of a two-region position: `false` for A, `true` for B.
  region : ∀ {A B} → Pos A B → Bool
  region (inA _) = false
  region (inB _) = true

  -- The A side of the interface, as a cut of `boolUp`.
  aSide : Cut boolUp
  aSide = past false

  -- The interface crossing crosses the A-side cut.
  cross-crosses-aSide : (A B : PathAlgebra) (I : Interface A B) →
    ∀ {p q} → C2.Step A B I cross p q → Crosses aSide (region p) (region q)
  cross-crosses-aSide A B I cross = edge-crosses-past boolUp-acyclic (refl , refl)

  -- A two-region trace containing a label splits at it.
  trace-split₂ : (A B : PathAlgebra) (I : Interface A B) →
    ∀ {p ls q} → C2.Trace A B I p ls q → ∀ {l} → l ∈ ls →
    Σ (List (CLabel A B)) λ ls₁ → Σ (List (CLabel A B)) λ ls₂ →
    Σ (Pos A B) λ m → Σ (Pos A B) λ m' →
      (ls ≡ ls₁ ++ (l ∷ ls₂)) × C2.Trace A B I p ls₁ m × C2.Step A B I l m m' × C2.Trace A B I m' ls₂ q
  trace-split₂ A B I nil ()
  trace-split₂ A B I (cons {p} {q₀} {ls = ls} hs ht) head = [] , ls , p , q₀ , refl , nil , hs , ht
  trace-split₂ A B I (cons {l = l₀} hs ht) (tail hl) with trace-split₂ A B I ht hl
  ... | ls₁ , ls₂ , m , m' , he , h₁ , hm , h₂ =
    (l₀ ∷ ls₁) , ls₂ , m , m' , cong (l₀ ∷_) he , cons hs h₁ , hm , h₂

  -- `no-back-cross`, lifted from one step to whole traces.
  trace-stays-in-B : (A B : PathAlgebra) (I : Interface A B) →
    ∀ {p ls q} → C2.Trace A B I p ls q → region p ≡ true → region q ≡ true
  trace-stays-in-B A B I nil h = h
  trace-stays-in-B A B I (cons la ht) ()
  trace-stays-in-B A B I (cons lb ht) h = trace-stays-in-B A B I ht refl
  trace-stays-in-B A B I (cons cross ht) ()

  -- Every interface crossing in a well-typed two-region trace crosses the
  -- A-side cut, which holds the trace's start and not its end.
  trace-cross-crosses-cut₂ : (A B : PathAlgebra) (I : Interface A B) →
    ∀ {p q ls} → C2.Trace A B I p ls q → cross ∈ ls →
    Crosses aSide false true × mem aSide (region p) × ¬ mem aSide (region q)
  trace-cross-crosses-cut₂ A B I {p} {q} ht hl with trace-split₂ A B I ht hl
  ... | _ , _ , _ , _ , _ , h₁ , cross , h₂ = hc , start p h₁ , end
    where
      hc : Crosses aSide false true
      hc = edge-crosses-past boolUp-acyclic (refl , refl)

      false≢true : false ≡ true → ⊥
      false≢true ()

      start : ∀ p {ls x} → C2.Trace A B I p ls (inA x) → mem aSide (region p)
      start (inA _) h = inj₁ refl
      start (inB _) h = ⊥-elim (false≢true (trace-stays-in-B A B I h refl))

      end : ¬ mem aSide (region q)
      end = subst (λ z → ¬ mem aSide z) (sym (trace-stays-in-B A B I h₂ refl)) (proj₂ hc)

open TwoRegion public

------------------------------------------------------------------------
-- Concrete exhibit: the theorems are not vacuous (Lean `CutExhibit`)

module CutExhibit where

  -- The one edge of `boolUp`.
  e₀ : boolUp false true
  e₀ = refl , refl

  -- A concrete trace of `twoTropical`: a hop of weight 2 in region `false`
  -- (cost 0 → 3), the crossing, a hop of weight 0 in region `true` (3 → 4).
  trace₀ : Trace (compose twoTropical bool-set boolUp-acyclic) (false , 0)
             (loc false 2 ∷ cross false true e₀ ∷ loc true 0 ∷ []) (true , 4)
  trace₀ = cons (sloc refl) (cons (scross e₀) (cons (sloc refl) nil))

  -- Its crossing leaves a cut that holds the start region and not the end.
  _ : Σ (Cut boolUp) λ C → Crosses C false true × mem C false × ¬ mem C true
  _ = trace-cross-crosses-cut twoTropical bool-set boolUp-acyclic trace₀ (tail head)

  -- No `boolUp` path ends in `false`.
  no-path-to-false : ∀ {x} → RPath boolUp x false → ⊥
  no-path-to-false p with boolUp-path p
  ... | _ , ()

  -- Membership of the principal cut `↓false` of `boolUp` is a proposition.
  past-false-prop : ∀ r → IsProp (mem (past {E = boolUp} false) r)
  past-false-prop false (inj₁ e) (inj₁ e') = cong inj₁ (bool-set e e')
  past-false-prop true  (inj₁ ()) _
  past-false-prop _     (inj₂ p)  _         = ⊥-elim (no-path-to-false p)
  past-false-prop _     (inj₁ _)  (inj₂ p)  = ⊥-elim (no-path-to-false p)

  -- The prefix of `trace₀` that stays in region `false` is a trace of the
  -- cut prefix `↓false` alone.
  _ : Σ (List (CLab (restrict twoTropical (past false)))) λ ls' →
        (map (labEmb twoTropical (past false)) ls' ≡ loc false 2 ∷ []) ×
        Trace (composeCut twoTropical bool-set boolUp-acyclic (past false) past-false-prop)
          ((false , inj₁ refl) , 0) ls' ((false , inj₁ refl) , 3)
  _ = composeCut-trace-reflect-of twoTropical bool-set boolUp-acyclic (past false) past-false-prop
        (cons (sloc refl) nil) (inj₁ refl) (inj₁ refl)

  -- Negative control: on a self-loop no cut is crossed.
  _ : (C : Cut {⊤} (λ _ _ → ⊤)) → ¬ Crosses C tt tt
  _ = λ C → path-back-crosses-no-cut (single tt) C
