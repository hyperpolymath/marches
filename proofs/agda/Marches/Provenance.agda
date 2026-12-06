{-# OPTIONS --safe --without-K --cubical-compatible #-}
{-
  Marches — path provenance as graded accumulation (Agda source of
  `Marches/Provenance.lean`, rung 3e).

  `Cut` answers WHERE a well-typed trace may go. This module answers WHAT a
  trace carries. A word of labels accumulates a grade (`accum`: `𝟙` for the
  empty word, `⊗` along the word); in one tropical region the end signature
  is the start sequenced with what the word carried; a crossing two-region
  trace has one shape; what crosses lives in the fibre of the crossing map;
  and in the region DAG the grade that reaches a crossing `r → r'` was
  accumulated by a trace of the cut prefix `↓r` alone.

  As in `Cut` (residual R5 in `docs/agda-lean-correspondence.adoc`), the two
  DAG theorems take `IsSet` of the region index and that the cut's
  membership is a proposition. For `carried-to-cross-in-past` the cut is
  `past r`, so the hypothesis is about `past r`.

  Provenance of the bridge. echo-types proves, in Agda, that a forgetful
  projection collapses records that differ in a provenance tag while the
  fibre `Echo f y := Σ x, f x ≡ y` keeps them apart. `fibre` here is that
  fibre for the crossing map, in marches' own terms; nothing imports or
  re-declares the echo-types Agda. The pairing is a table row
  (docs/kcut-correspondence.adoc), ASSUMED, under falsifier F6.

  Delimitation unchanged: nothing here is protocol convergence; that ground
  is agda-routing's (LIMITATIONS.adoc).
-}
module Marches.Provenance where

open import Marches.Prelude
open import Marches.Basic
open import Marches.Digraph
open import Marches.Tropical
open import Marches.Reassembly
open import Marches.Cut
import Marches.Compose as C2

------------------------------------------------------------------------
-- Grades: what a word of labels accumulates (Lean namespace `Grade`)

-- A grade monoid: `seq` is `⊗`, `one` is `𝟙`. Three laws, not K-4's two.
record Grade : Set₁ where
  field
    G         : Set
    seq       : G → G → G
    one       : G
    seq-assoc : ∀ a b c → seq (seq a b) c ≡ seq a (seq b c)
    seq-unitl : ∀ a → seq one a ≡ a
    seq-unitr : ∀ a → seq a one ≡ a

module _ (g : Grade) where
  open Grade g

  -- The grade a word of labels accumulates, label by label from the left.
  accum : {L : Set} → (L → G) → List L → G
  accum cost []       = one
  accum cost (l ∷ ls) = seq (cost l) (accum cost ls)

  accum-nil : {L : Set} (cost : L → G) → accum cost [] ≡ one
  accum-nil cost = refl

  accum-cons : {L : Set} (cost : L → G) (l : L) (ls : List L) →
    accum cost (l ∷ ls) ≡ seq (cost l) (accum cost ls)
  accum-cons cost l ls = refl

  accum-singleton : {L : Set} (cost : L → G) (l : L) → accum cost (l ∷ []) ≡ cost l
  accum-singleton cost l = seq-unitr (cost l)

  -- Accumulation is a monoid homomorphism from label words.
  accum-append : {L : Set} (cost : L → G) → ∀ (ls₁ ls₂ : List L) →
    accum cost (ls₁ ++ ls₂) ≡ seq (accum cost ls₁) (accum cost ls₂)
  accum-append cost []        ls₂ = sym (seq-unitl _)
  accum-append cost (l ∷ ls₁) ls₂ =
    ≡-trans (cong (seq (cost l)) (accum-append cost ls₁ ls₂))
            (sym (seq-assoc (cost l) (accum cost ls₁) (accum cost ls₂)))

  -- Accumulation reads through a relabelling.
  accum-map : {L L' : Set} (cost : L → G) (f : L' → L) → ∀ (ls : List L') →
    accum cost (map f ls) ≡ accum (λ l → cost (f l)) ls
  accum-map cost f []       = refl
  accum-map cost f (l ∷ ls) = cong (seq (cost (f l))) (accum-map cost f ls)

------------------------------------------------------------------------
-- The tropical grade: provenance in one region (Lean namespace
-- `TropicalGrade`, here `TropicalProvenance`, because a module of another
-- file cannot be extended)

-- Lean's `Nat.add_assoc`, for `+` recursing on its second argument.
+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc a b zero    = refl
+-assoc a b (suc c) = cong suc (+-assoc a b c)

module TropicalProvenance where
  open TropicalGrade using (seq; one; seq-unitl)

  -- The (min, +) grade as a monoid: `⊗` is `+`, `𝟙` is `0`.
  grade : Grade
  grade = record
    { G = ℕ ; seq = seq ; one = one
    ; seq-assoc = +-assoc ; seq-unitl = seq-unitl ; seq-unitr = λ a → refl }

  -- The cost a label carries: `w + 1`, as `ext-eq-seq` reads extension.
  cost : ℕ → ℕ
  cost w = w + 1

  -- The grade a tropical word carries.
  carried : List ℕ → ℕ
  carried ls = accum grade cost ls

  carried-nil : carried [] ≡ one
  carried-nil = refl

  carried-cons : ∀ w ls → carried (w ∷ ls) ≡ seq (cost w) (carried ls)
  carried-cons w ls = refl

  carried-append : ∀ ls₁ ls₂ → carried (ls₁ ++ ls₂) ≡ seq (carried ls₁) (carried ls₂)
  carried-append ls₁ ls₂ = accum-append grade cost ls₁ ls₂

  -- PROVENANCE, one region: running a word from `a` lands at
  -- `a ⊗ carried(word)`.
  run-eq-seq-carried : ∀ (ls : List ℕ) (a : ℕ) → run TropicalNat ls a ≡ seq a (carried ls)
  run-eq-seq-carried []       a = refl
  run-eq-seq-carried (w ∷ ls) a =
    ≡-trans (run-eq-seq-carried ls (a + (w + 1))) (+-assoc a (w + 1) (carried ls))

  private
    suc-+ : ∀ a c → suc a + c ≡ suc (a + c)
    suc-+ a zero    = refl
    suc-+ a (suc c) = cong suc (suc-+ a c)

    zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
    zero≢suc ()

    +suc-≢ : ∀ a k → a + suc k ≢ a
    +suc-≢ a k e = <-irrefl a (subst (λ z → suc a ≤ z) e (≤-suc (≤-add-right a k)))

  -- A non-empty word carries a non-unit grade.
  carried-cons-ne-one : ∀ w ls → carried (w ∷ ls) ≢ one
  carried-cons-ne-one w ls e = zero≢suc (≡-trans (sym e) (suc-+ w (carried ls)))

  -- Loop-freedom recovered from provenance.
  no-return-of-carried : ∀ w ls a → run TropicalNat (w ∷ ls) a ≢ a
  no-return-of-carried w ls a h =
    +suc-≢ a (w + carried ls)
      (≡-trans (cong (a +_) (sym (suc-+ w (carried ls))))
               (≡-trans (sym (run-eq-seq-carried (w ∷ ls) a)) h))


------------------------------------------------------------------------
-- What crosses the interface: the shape of a crossing trace

module _ (A B : PathAlgebra) (I : C2.Interface A B) where
  open C2 using (Pos; inA; inB; CLabel; la; lb; cross; nil; cons)

  -- A trace that starts in B is a B-word, and ends where that word runs to.
  trace-from-B : ∀ {p ls q} → C2.Trace A B I p ls q → ∀ x → p ≡ inB x →
    Σ (List (Label B)) λ bs → (ls ≡ map lb bs) × (q ≡ inB (run B bs x))
  trace-from-B nil x hx = [] , refl , hx
  trace-from-B (cons la ht) x ()
  trace-from-B (cons (lb {l}) ht) x refl with trace-from-B ht _ refl
  ... | bs , hls , hq = (l ∷ bs) , cong (lb l ∷_) hls , hq
  trace-from-B (cons cross ht) x ()

  -- SHAPE: a well-typed two-region trace that crosses is an A-word from an
  -- A-start, the crossing, then a B-word. Typing alone gives this.
  trace-cross-shape : ∀ {p ls q} → C2.Trace A B I p ls q → cross ∈ ls →
    Σ (Carrier A) λ a₀ → Σ (List (Label A)) λ as → Σ (List (Label B)) λ bs →
      (p ≡ inA a₀) × (ls ≡ map la as ++ (cross ∷ map lb bs)) ×
      (q ≡ inB (run B bs (C2.τ I (run A as a₀))))
  trace-cross-shape nil ()
  trace-cross-shape (cons (la {l} {x}) ht') (tail hl') with trace-cross-shape ht' hl'
  ... | a₀ , as , bs , refl , hls , hq = x , (l ∷ as) , bs , refl , cong (la l ∷_) hls , hq
  trace-cross-shape (cons lb ht') (tail hl') with trace-cross-shape ht' hl'
  ... | a₀ , as , bs , () , _ , _
  trace-cross-shape (cons (cross {x}) ht') _ with trace-from-B ht' _ refl
  ... | bs , hls , hq = x , [] , bs , refl , cong (cross ∷_) hls , hq

------------------------------------------------------------------------
-- The fibre of the crossing map (echo-types bridge; Lean `Interface.fibre`
-- and `Interface.carried`)

module InterfaceFibre {A B : PathAlgebra} (I : C2.Interface A B) where

  -- The A-signatures that cross to `y`: the preimage fibre of `τ`.
  fibre : Carrier B → Set
  fibre y = Σ (Carrier A) λ x → C2.τ I x ≡ y

  -- What a crossing trace carries: the A-signature at the crossing.
  carried : (a₀ : Carrier A) (as : List (Label A)) → fibre (C2.τ I (run A as a₀))
  carried a₀ as = run A as a₀ , refl

-- Every crossing trace lands at the point its carried signature crosses to.
trace-cross-lands : (A B : PathAlgebra) (I : C2.Interface A B) →
  ∀ {p ls q} → C2.Trace A B I p ls q → C2.cross ∈ ls →
  Σ (Carrier A) λ a₀ → Σ (List (Label A)) λ as → Σ (List (Label B)) λ bs →
    q ≡ C2.inB (run B bs (C2.τ I (proj₁ (InterfaceFibre.carried I a₀ as))))
trace-cross-lands A B I ht hl with trace-cross-shape A B I ht hl
... | a₀ , as , bs , _ , _ , hq = a₀ , as , bs , hq

------------------------------------------------------------------------
-- Cuts of the region DAG: what reaches a crossing is accumulated in the
-- prefix (Lean namespace `DiscSys`)

module ProvenanceCut (S : DiscSys) where
  open DiscSys S using (R; E)

  -- The grade that reaches a point inside a cut was accumulated by a trace
  -- of the cut prefix alone, label for label.
  carried-in-cut : (hset : IsSet R) (hacyc : Acyclic E) (C : Cut E)
    (hprop : ∀ r → IsProp (mem C r)) (g : Grade) (cost : CLab S → Grade.G g) →
    ∀ {p ls q} (ht : Trace (compose S hset hacyc) p ls q) (hq : mem C (proj₁ q)) →
    Σ (List (CLab (restrict S C))) λ ls' →
      (map (labEmb S C) ls' ≡ ls) ×
      (accum g cost ls ≡ accum g (λ l → cost (labEmb S C l)) ls') ×
      Trace (composeCut S hset hacyc C hprop)
        ((proj₁ p , trace-mem-back S hset hacyc C ht hq) , proj₂ p) ls' ((proj₁ q , hq) , proj₂ q)
  carried-in-cut hset hacyc C hprop g cost ht hq
    with composeCut-trace-reflect S hset hacyc C hprop ht hq
  ... | ls' , hmap , ht' =
    ls' , hmap ,
    ≡-trans (cong (accum g cost) (sym hmap)) (accum-map g cost (labEmb S C) ls') ,
    ht'

  -- The grade that reaches a crossing `r → r'` was accumulated inside the
  -- principal cut `↓r`.
  carried-to-cross-in-past : (hset : IsSet R) (hacyc : Acyclic E) (g : Grade)
    (cost : CLab S → Grade.G g) →
    ∀ {p ls q} (ht : Trace (compose S hset hacyc) p ls q) →
    ∀ {r r'} {e : E r r'} → cross r r' e ∈ ls →
    (hprop : ∀ x → IsProp (mem (past {E = E} r) x)) →
    Σ (List (CLab S)) λ ls₁ → Σ (List (CLab S)) λ ls₂ →
      (ls ≡ ls₁ ++ (cross r r' e ∷ ls₂)) ×
      (accum g cost ls ≡ Grade.seq g (accum g cost ls₁)
                           (Grade.seq g (cost (cross r r' e)) (accum g cost ls₂))) ×
      Σ (List (CLab (restrict S (past r)))) λ ls₁' →
      Σ (Discipline.Pos (composeCut S hset hacyc (past r) hprop)) λ p' →
      Σ (Discipline.Pos (composeCut S hset hacyc (past r) hprop)) λ m' →
        (posEmb S (past r) p' ≡ p) × (proj₁ (posEmb S (past r) m') ≡ r) ×
        (map (labEmb S (past r)) ls₁' ≡ ls₁) ×
        (accum g cost ls₁ ≡ accum g (λ l → cost (labEmb S (past r) l)) ls₁') ×
        Trace (composeCut S hset hacyc (past r) hprop) p' ls₁' m'
  carried-to-cross-in-past hset hacyc g cost {p} ht {r} {r'} {e} hl hprop
    with trace-split (compose S hset hacyc) ht hl
  ... | ls₁ , ls₂ , m , _ , he , h₁ , hm , _ with cross-step-regions S hm
  ... | hmr , _ with composeCut-trace-reflect-of S hset hacyc (past r) hprop h₁
                       (trace-mem-back S hset hacyc (past r) h₁ (inj₁ hmr)) (inj₁ hmr)
  ... | ls₁' , hmap , ht' =
    ls₁ , ls₂ , he ,
    ≡-trans (cong (accum g cost) he) (accum-append g cost ls₁ (cross r r' e ∷ ls₂)) ,
    ls₁' , ((proj₁ p , trace-mem-back S hset hacyc (past r) h₁ (inj₁ hmr)) , proj₂ p) ,
    ((proj₁ m , inj₁ hmr) , proj₂ m) , refl , hmr , hmap ,
    ≡-trans (cong (accum g cost) (sym hmap)) (accum-map g cost (labEmb S (past r)) ls₁') ,
    ht'

open ProvenanceCut public

------------------------------------------------------------------------
-- Concrete exhibits: the theorems are not vacuous (Lean
-- `ProvenanceExhibit`)

module ProvenanceExhibit where
  open TropicalGrade using (seq; one)
  open TropicalProvenance
  open C2 using (Interface; Pos; inA; inB; la; lb; cross; nil; cons)

  -- One region: the word `[2, 0]` carries `4`, and running it from `0`
  -- lands at `0 ⊗ 4`.
  _ : (carried (2 ∷ 0 ∷ []) ≡ 4) × (run TropicalNat (2 ∷ 0 ∷ []) 0 ≡ seq 0 (carried (2 ∷ 0 ∷ [])))
  _ = refl , run-eq-seq-carried (2 ∷ 0 ∷ []) 0

  -- The identity crossing between two tropical regions.
  idI : Interface TropicalNat TropicalNat
  idI = record { τ = λ x → x }

  -- A collapsing crossing: every A-signature crosses to cost `0`.
  zeroI : Interface TropicalNat TropicalNat
  zeroI = record { τ = λ _ → 0 }

  -- Under the identity crossing the grade crosses intact.
  id-carries : ∀ a₀ as bs →
    run TropicalNat bs (C2.τ idI (run TropicalNat as a₀)) ≡ seq a₀ (carried (as ++ bs))
  id-carries a₀ as bs =
    ≡-trans (run-eq-seq-carried bs (run TropicalNat as a₀))
      (≡-trans (cong (λ z → z + carried bs) (run-eq-seq-carried as a₀))
        (≡-trans (+-assoc a₀ (carried as) (carried bs))
          (cong (a₀ +_) (sym (carried-append as bs)))))

  -- Under the collapsing crossing the A-grade is forgotten.
  zero-forgets : ∀ a₀ as as' bs →
    run TropicalNat bs (C2.τ zeroI (run TropicalNat as a₀)) ≡
    run TropicalNat bs (C2.τ zeroI (run TropicalNat as' a₀))
  zero-forgets a₀ as as' bs = refl

  -- ...and the fibre over the landing point still tells the two apart.
  zero-fibre-distinguishes :
    proj₁ (InterfaceFibre.carried zeroI 0 (0 ∷ [])) ≢ proj₁ (InterfaceFibre.carried zeroI 0 (1 ∷ []))
  zero-fibre-distinguishes ()

  -- Two well-typed traces over the collapsing crossing, from the same start,
  -- with different A-words, to the same end.
  collapse₀ : C2.Trace TropicalNat TropicalNat zeroI (inA 0) (la 0 ∷ cross ∷ lb 0 ∷ []) (inB 1)
  collapse₀ = cons la (cons cross (cons lb nil))

  collapse₁ : C2.Trace TropicalNat TropicalNat zeroI (inA 0) (la 1 ∷ cross ∷ lb 0 ∷ []) (inB 1)
  collapse₁ = cons la (cons cross (cons lb nil))

  -- The shape theorem on `collapse₀`.
  _ : Σ ℕ λ a₀ → Σ (List ℕ) λ as → Σ (List ℕ) λ bs →
        (Pos.inA {A = TropicalNat} {B = TropicalNat} 0 ≡ inA a₀) ×
        ((la 0 ∷ cross ∷ lb 0 ∷ []) ≡ map la as ++ (cross ∷ map lb bs)) ×
        (Pos.inB {A = TropicalNat} {B = TropicalNat} 1 ≡
           inB (run TropicalNat bs (C2.τ zeroI (run TropicalNat as a₀))))
  _ = trace-cross-shape TropicalNat TropicalNat zeroI collapse₀ (tail head)

  -- The composite exhibit of `Cut`, graded: local labels cost `w + 1`, the
  -- crossing costs `𝟙`.
  cost₀ : CLab twoTropical → ℕ
  cost₀ (loc _ w)     = cost w
  cost₀ (cross _ _ _) = one

  word₀ : List (CLab twoTropical)
  word₀ = loc false 2 ∷ cross false true CutExhibit.e₀ ∷ loc true 0 ∷ []

  -- `trace₀` runs cost 0 → 4, and its word carries `4`.
  _ : accum grade cost₀ word₀ ≡ 4
  _ = refl

  -- `carried-to-cross-in-past` on `trace₀`.
  _ = carried-to-cross-in-past twoTropical bool-set boolUp-acyclic grade cost₀
        CutExhibit.trace₀ (tail head) CutExhibit.past-false-prop
