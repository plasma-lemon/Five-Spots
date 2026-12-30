module

public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Reconstruction of binary and three-valued signals on finite abelian groups

The definitions below spell out the conventions in Five-Spots v1.0, §1.
The only imported dependency is a Mathlib module also used by the proof.
The final declaration is the specification for Comparator. The proof lives
in a separate module with the same declarations.
-/
set_option autoImplicit false
namespace FiveSpots

/-- An additive abelian group on a small type. The four laws, together with commutativity, give two-sided identity and inverse. -/
class Ab (P : Type) extends Add P, Zero P, Neg P where
  assoc (x y z : P) : x + y + z = x + (y + z)
  comm (x y : P) : x + y = y + x
  zero_add (x : P) : 0 + x = x
  neg_add (x : P) : -x + x = 0

variable {P : Type} [Ab P]
/-- The sum of n copies of a group element, with the empty sum equal to zero. -/
def mulN (x : P) : Nat → P
  | 0 => 0
  | n+1 => mulN x n + x

/- Lean reuses the first pattern matcher of each shape in a module.
The proof introduces the list matchers in total and Sp. Keeping those
definitions here gives reads and Combo the same generated helpers in
both modules. None of the four definitions below is a hypothesis. -/
variable {I : Type}

/-- Twice a group element. -/
def dbl (a : P) := a + a

/-- Membership in the subgroup of doubles. -/
def Even (a : P) : Prop := ∃ w : P, a = dbl w

/-- Sum of a function over a list, including multiplicities. -/
def total (f : I → P) : List I → P
  | [] => 0
  | x::xs => f x + total f xs

/-- Membership in the span of a list modulo the subgroup of doubles. -/
def Sp : List P → P → Prop
  | [], v => Even v
  | x::xs, v => Sp xs v ∨ Sp xs (x+v)

/-- A sum of nonnegative integer multiples of the listed elements, with a separate coefficient for each entry. -/
def Combo : List P → P → Prop
  | [], x => x = 0
  | a::xs, x => ∃ (n : Nat) (y : P), Combo xs y ∧ x = mulN a n + y

end FiveSpots

namespace FiveSpots.Fourier.Gluing.Decomp

/-- Generation by at most r elements. Each group element must be a difference of two nonnegative combinations of a single generating list. -/
def RankBound (G : Type) [Ab G] (r : Nat) : Prop :=
  ∃ gs : List G, gs.length ≤ r ∧ ∀ x : G,
    ∃ u v, Combo gs u ∧ Combo gs v ∧ x = u + -v

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Spectrum
variable {Z : Type} [Ab Z]

/-- Every offset in the list lands on a true site after adding the origin x. Repetitions are allowed. -/
def hit (b : Z → Bool) (x : Z) (ts : List Z) : Bool :=
  ts.all (fun t => b (x+t))

/-- Number of successful origins for this pattern, counting each placement even when the pattern has a nontrivial stabilizer. -/
def count (sites : List Z) (b : Z → Bool) (ts : List Z) : Nat :=
  (sites.filter (fun x => hit b x ts)).length

/-- Equal binary placement counts on every list of lengths 1 through K, including repeated offsets. -/
def SameCounts (sites : List Z) (K : Nat) (b c : Z → Bool) : Prop :=
  ∀ ts : List Z, 1 ≤ ts.length → ts.length ≤ K → count sites b ts = count sites c ts

end FiveSpots.Fourier.Spectrum

namespace FiveSpots.Fourier.Inversion

/-- A finite enumeration of the whole type with no repeated entries. -/
structure Listing (I : Type) where
  elems : List I
  nd : elems.Nodup
  all : ∀ i, i ∈ elems

end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion.Three
variable {Z : Type} [Ab Z]

/-- The product of the numerical values at the translated offsets. The empty product is one. -/
def reads (b : Z → Nat) (x : Z) : List Z → Nat
  | [] => 1
  | t :: ts => b (x+t) * reads b x ts

/-- The sum over origins of products of the shifted numerical values. -/
def count (sites : List Z) (b : Z → Nat) (ts : List Z) : Nat :=
  (sites.map (fun x => reads b x ts)).sum

/-- Equality of numerical product sums on all offset lists of lengths 1 through K, with repetition allowed. -/
def SameData (sites : List Z) (K : Nat) (b c : Z → Nat) : Prop :=
  ∀ ts : List Z, 1 ≤ ts.length → ts.length ≤ K → count sites b ts = count sites c ts

end FiveSpots.Fourier.Inversion.Three

namespace FiveSpots
open Fourier Fourier.Gluing.Decomp Fourier.Inversion

/-- The minimum number of generators of Z is exactly r. -/
def ExactRank (Z : Type) [Ab Z] (r : Nat) : Prop :=
  RankBound Z r ∧ ∀ n : Nat, n < r → ¬ RankBound Z n

/-- When the binary data through order k agree, one translation carries the first signal to the second. -/
def BinarySuffices {Z : Type} [Ab Z] (l : Listing Z) (k : Nat) : Prop :=
  ∀ b c : Z → Bool, Spectrum.SameCounts l.elems k b c →
    ∃ t : Z, ∀ x : Z, b x = c (t+x)

/-- Reconstruction up to translation from numerical product sums through order k for values 0, 1, 2. There are no additional tests for individual colours. -/
def TernarySuffices {Z : Type} [Ab Z] (l : Listing Z) (k : Nat) : Prop :=
  ∀ b c : Z → Fin 3, Three.SameData l.elems k (fun x => (b x).val) (fun x => (c x).val) →
    ∃ t : Z, ∀ x : Z, b x = c (t+x)

/-- Universal reconstruction at orders 2r+2 and 3r+3, respectively, for every finite abelian group with at most r generators. -/
def UpperBounds (r : Nat) : Prop :=
  ∀ (Z : Type) [Ab Z] (l : Listing Z), RankBound Z r →
    BinarySuffices l (2*r+2) ∧ TernarySuffices l (3*r+3)

/-- On this group of exact rank r each of the two indicated thresholds is necessary and sufficient. -/
def Attains {Z : Type} [Ab Z] (l : Listing Z) (r : Nat) : Prop :=
  ExactRank Z r ∧
  (∀ k : Nat, BinarySuffices l k ↔ 2*r+2 ≤ k) ∧
  (∀ k : Nat, TernarySuffices l k ↔ 3*r+3 ≤ k)

/-- One finite abelian group of exact rank r realizes both worst cases, possibly with different pairs of signals. -/
def CommonMaximum (r : Nat) : Prop :=
  ∃ (Z : Type) (a : Ab Z) (l : Listing Z), @Attains Z a l r

end FiveSpots

namespace FiveSpotsComplex

/-- Five-Spots v1.0, main theorem. For each positive rank the two upper bounds hold universally and a single group of that rank attains both. -/
theorem five_spots (r : Nat) (hr : 1 ≤ r) :
    FiveSpots.UpperBounds r ∧ FiveSpots.CommonMaximum r := by
  sorry

end FiveSpotsComplex
