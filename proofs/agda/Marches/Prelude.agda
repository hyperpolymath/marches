{-# OPTIONS --safe --without-K --cubical-compatible #-}
{-
  Marches — the little logic the Agda development needs.

  No standard library: the import cone is this repository plus the
  modules Agda ships (Agda.Primitive, Agda.Builtin.*), in step with the
  Lean development, which uses core Lean and no Mathlib. Every
  definition here is the textbook one.
-}
module Marches.Prelude where

open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality public using (_≡_; refl)
open import Agda.Builtin.List     public using (List; []; _∷_)

infix  3 ¬_
infixr 1 _⊎_

-- The empty type, and negation as a map into it.
data ⊥ : Set where

¬_ : Set → Set
¬ P = P → ⊥

-- Disjunction (Lean's `Or`).
data _⊎_ (P Q : Set) : Set where
  inj₁ : P → P ⊎ Q
  inj₂ : Q → P ⊎ Q

sym : {X : Set} {x y : X} → x ≡ y → y ≡ x
sym refl = refl

subst : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
subst P refl px = px

≡-trans : {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
≡-trans refl q = q

-- Uniqueness of identity proofs for one type: the type is a *set*. Agda is
-- run without K, so this is a hypothesis where it is needed (residual R5 in
-- `docs/agda-lean-correspondence.adoc`). In Lean every type is a set.
IsSet : Set → Set
IsSet X = ∀ {x y : X} (p q : x ≡ y) → p ≡ q

⊥-elim : {X : Set} → ⊥ → X
⊥-elim ()

-- Natural numbers and their order, defined as Lean's core library defines
-- them: `Nat.le` has the constructors `refl : n ≤ n` and
-- `step : n ≤ m → n ≤ m + 1`, and `n < m` is `n + 1 ≤ m`.
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

infix 4 _≤_ _<_

data _≤_ (n : ℕ) : ℕ → Set where
  refl : n ≤ n
  step : ∀ {m} → n ≤ m → n ≤ suc m

_<_ : ℕ → ℕ → Set
n < m = suc n ≤ m

-- Inequality (Lean's `≠`: `a ≠ b` is `a = b → False`).
infix 4 _≢_
_≢_ : {X : Set} → X → X → Set
x ≢ y = ¬ (x ≡ y)

-- Dependent pairs, the counterpart of Lean's `∃` (residual R1: Lean's `∃`
-- is a `Prop`, this is a type with its witness inside).
infixr 4 _,_
record Σ {a b : Level} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    proj₁ : A
    proj₂ : B proj₁

open Σ public

∃ : {a b : Level} {A : Set a} → (A → Set b) → Set (a ⊔ b)
∃ {A = A} B = Σ A B

-- Logical equivalence, with Lean's field names for `Iff`.
infix 3 _↔_
record _↔_ (P Q : Set) : Set where
  constructor mk↔
  field
    mp  : P → Q
    mpr : Q → P

open _↔_ public

↔-sym : {P Q : Set} → P ↔ Q → Q ↔ P
↔-sym e = mk↔ (mpr e) (mp e)

↔-trans : {P Q R : Set} → P ↔ Q → Q ↔ R → P ↔ R
↔-trans e f = mk↔ (λ x → mp f (mp e x)) (λ z → mpr e (mpr f z))

-- Non-dependent pairs (Lean's `Prod`, with `.1` and `.2` as `proj₁` and
-- `proj₂`).
infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

-- The order is transitive (Lean's `Nat.le_trans`), by induction on the
-- second proof, as `Nat.le` is defined.
≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans p refl     = p
≤-trans p (step q) = step (≤-trans p q)

-- The unit type (Lean's `Unit`, a structure with one constructor).
record ⊤ : Set where
  constructor tt

-- Booleans (Lean's `Bool`) and negation (Lean's `!`, which is `not`).
open import Agda.Builtin.Bool public using (Bool; true; false)

not : Bool → Bool
not true  = false
not false = true

-- Addition as core Lean defines `Nat.add`: by recursion on the SECOND
-- argument (`a + 0 = a`, `a + (b + 1) = (a + b) + 1`), so `a + (w + 1)`
-- reduces as it does in Lean.
infixl 6 _+_
_+_ : ℕ → ℕ → ℕ
a + zero  = a
a + suc b = suc (a + b)

cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
cong f refl = refl

if_then_else_ : {X : Set} → Bool → X → X → X
if true  then x else y = x
if false then x else y = y

-- Lean's `Nat.ble`, with its three equations; core Lean decides `n ≤ m`
-- (`Nat.decLe`) by computing it.
_≤ᵇ_ : ℕ → ℕ → Bool
zero  ≤ᵇ _     = true
suc _ ≤ᵇ zero  = false
suc n ≤ᵇ suc m = n ≤ᵇ m

-- Lean's `min` on `Nat` (`minOfLe`): `if x ≤ y then x else y`.
min : ℕ → ℕ → ℕ
min x y = if x ≤ᵇ y then x else y

-- Order lemmas (Lean's `Nat.succ_le_succ`, `Nat.zero_le`, `Nat.le_add_right`,
-- `Nat.lt_irrefl`, `Nat.le_of_lt`, `Nat.lt_trans`).
≤-suc : ∀ {m n} → m ≤ n → suc m ≤ suc n
≤-suc refl     = refl
≤-suc (step p) = step (≤-suc p)

z≤n : ∀ n → zero ≤ n
z≤n zero    = refl
z≤n (suc n) = step (z≤n n)

≤-add-right : ∀ a w → a ≤ a + w
≤-add-right a zero    = refl
≤-add-right a (suc w) = step (≤-add-right a w)

<-irrefl : ∀ n → ¬ (n < n)
<-irrefl zero    ()
<-irrefl (suc n) (step p) = <-irrefl n (≤-trans (step refl) p)

≤-of-< : ∀ {a b} → a < b → a ≤ b
≤-of-< h = ≤-trans (step refl) h

<-trans : ∀ {a b c} → a < b → b < c → a < c
<-trans h1 h2 = ≤-trans h1 (≤-of-< h2)

-- `≤ᵇ` reflects `≤` (Lean's `Nat.ble_eq_true_of_le` and
-- `Nat.le_of_ble_eq_true`).
≤ᵇ-refl : ∀ n → n ≤ᵇ n ≡ true
≤ᵇ-refl zero    = refl
≤ᵇ-refl (suc n) = ≤ᵇ-refl n

≤ᵇ-step : ∀ m n → m ≤ᵇ n ≡ true → m ≤ᵇ suc n ≡ true
≤ᵇ-step zero    n       h = refl
≤ᵇ-step (suc m) zero    ()
≤ᵇ-step (suc m) (suc n) h = ≤ᵇ-step m n h

≤→≤ᵇ : ∀ {m n} → m ≤ n → m ≤ᵇ n ≡ true
≤→≤ᵇ {m} refl              = ≤ᵇ-refl m
≤→≤ᵇ {m} {suc n} (step p)  = ≤ᵇ-step m n (≤→≤ᵇ p)

≤ᵇ→≤ : ∀ m n → m ≤ᵇ n ≡ true → m ≤ n
≤ᵇ→≤ zero    n       _ = z≤n n
≤ᵇ→≤ (suc m) zero    ()
≤ᵇ→≤ (suc m) (suc n) h = ≤-suc (≤ᵇ→≤ m n h)

-- Lists: Lean's `List.append`, `List.map` and membership `List.Mem`, whose
-- constructors are `head` and `tail`.
infixr 5 _++_
_++_ : {X : Set} → List X → List X → List X
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : {X Y : Set} → (X → Y) → List X → List Y
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

infix 4 _∈_
data _∈_ {X : Set} (x : X) : List X → Set where
  head : ∀ {xs}   → x ∈ (x ∷ xs)
  tail : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

-- Propositions, and the two facts about them that the Cut group needs.
-- Lean's `Prop` is proof-irrelevant by definition; here it is a
-- hypothesis where a statement depends on it (residual R5).
IsProp : Set → Set
IsProp X = (x y : X) → x ≡ y

private
  ≡-trans-refl : {X : Set} {x y : X} (p : x ≡ y) → ≡-trans p refl ≡ p
  ≡-trans-refl refl = refl

  ≡-cancel : {X : Set} {x y z : X} (r : x ≡ y) (p q : y ≡ z) →
    ≡-trans r p ≡ ≡-trans r q → p ≡ q
  ≡-cancel refl p q e = e

-- A proposition is a set. Only J is used.
isProp→isSet : {X : Set} → IsProp X → IsSet X
isProp→isSet {X} h {x} {y} p q =
  ≡-cancel (h x x) p q (≡-trans (lem p) (sym (lem q)))
  where
    lem : ∀ {z} (p : x ≡ z) → ≡-trans (h x x) p ≡ h x z
    lem refl = ≡-trans-refl (h x x)

-- A Σ-type over a set, with propositional fibres, is a set. Only J is used.
Σ-set : {A : Set} {B : A → Set} → IsSet A → (∀ a → IsProp (B a)) → IsSet (Σ A B)
Σ-set {A} {B} hA hB {x} {y} p q =
  ≡-trans (canon p) (≡-trans (cong (λ α → pair= α (proj₂ x) (proj₂ y)) (hA (cong proj₁ p) (cong proj₁ q)))
                             (sym (canon q)))
  where
    pair= : ∀ {a b} (α : a ≡ b) (u : B a) (v : B b) → (a , u) ≡ (b , v)
    pair= {a} refl u v = cong (λ w → a , w) (hB a u v)

    canon : ∀ {y} (p : x ≡ y) → p ≡ pair= (cong proj₁ p) (proj₂ x) (proj₂ y)
    canon refl = sym (cong (cong (λ w → proj₁ x , w)) (isProp→isSet (hB (proj₁ x)) (hB (proj₁ x) (proj₂ x) (proj₂ x)) refl))
