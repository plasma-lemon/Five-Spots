module

public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Five-Spots v1.0 | Exact binary and three-valued reconstruction orders

Project direction by Plasma Lemon. Proof and Lean formalization by ChatGPT.
Based on https://github.com/plasma-lemon/Five-Spots/blob/v1.0/main.tex
The elementary support argument and slice proof differ from the manuscript.
Check with Lean 4.37.1 and mathlib v4.37.1.
Main theorem: FiveSpotsComplex.five_spots
The joint witness uses a selector of order 30(r+1)+1, coprime to 30.
The allowed offset lists may contain repeated entries.
Rank one uses a finite orbit of scaled binary patterns, an elementary
argument with finite sums of roots of unity and differences of units.
-/
set_option autoImplicit false
set_option linter.all false
namespace FiveSpots

class Ab (P : Type) extends Add P, Zero P, Neg P where
  assoc (x y z : P) : x + y + z = x + (y + z)
  comm (x y : P) : x + y = y + x
  zero_add (x : P) : 0 + x = x
  neg_add (x : P) : -x + x = 0

variable {P : Type} [Ab P] {I : Type}

attribute [simp] Ab.zero_add Ab.neg_add
instance : Std.Associative (α := P) (· + ·) := ⟨Ab.assoc⟩
instance : Std.Commutative (α := P) (· + ·) := ⟨Ab.comm⟩

@[simp] theorem add_zero (x : P) : x + 0 = x := by rw [Ab.comm, Ab.zero_add]
@[simp] theorem add_neg (x : P) : x + -x = 0 := by rw [Ab.comm, Ab.neg_add]
theorem cancel (x y : P) : (-x + y) + x = y := by
  rw [show (-x + y) + x = (-x + x) + y from by ac_rfl]; simp
theorem neg_unique {x y : P} (h : x + y = 0) : y = -x := by
  calc
    y = (-x + y) + x := (cancel x y).symm
    _ = -x + (x + y) := by ac_rfl
    _ = -x := by rw [h, add_zero]
theorem neg_sum (a b : P) : -(a+b) = -a + -b := by
  symm; apply neg_unique
  rw [show (a+b)+(-a + -b) = (a + -a)+(b + -b) from by ac_rfl]; simp

def dbl (a : P) := a + a
def Even (a : P) : Prop := ∃ w : P, a = dbl w

theorem dbl_add (x y : P) : dbl (x+y) = dbl x + dbl y := by unfold dbl; ac_rfl
@[simp] theorem dbl_zero : dbl (0 : P) = 0 := by simp [dbl]
theorem Even.zero : Even (0 : P) := ⟨0, dbl_zero.symm⟩
theorem Even.twice (x : P) : Even (x+x) := ⟨x,rfl⟩
theorem Even.add {x y : P} (hx : Even x) (hy : Even y) : Even (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, (dbl_add a b).symm⟩
theorem Even.neg {x : P} (h : Even x) : Even (-x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨-a,neg_sum a a⟩
theorem Even.remove {x y : P} (h : Even (x+y)) (k : Even x) : Even y := by
  have t := k.neg.add h
  rwa [← Ab.assoc, Ab.neg_add, Ab.zero_add] at t

def mulN (x : P) : Nat → P
  | 0 => 0
  | n+1 => mulN x n + x
theorem mulN_add (x : P) (m n : Nat) : mulN x (m+n) = mulN x m + mulN x n := by
  induction n with
  | zero => simp [mulN]
  | succ n ih => rw [← Nat.add_assoc, mulN, ih, mulN, Ab.assoc]
theorem mulN_sum (x y : P) (n : Nat) : mulN (x+y) n = mulN x n + mulN y n := by
  induction n with
  | zero => simp [mulN]
  | succ n ih => simp only [mulN,ih]; ac_rfl
theorem mulN_neg (x : P) (n : Nat) : mulN (-x) n = -mulN x n := by
  apply neg_unique
  rw [← mulN_sum,add_neg]
  induction n with
  | zero => rfl
  | succ n ih => simp [mulN,ih]

def powTwo : Nat → P → P
  | 0, x => x
  | n+1, x => dbl (powTwo n x)

def total (f : I → P) : List I → P
  | [] => 0
  | x::xs => f x + total f xs
def parity (b : I → Bool) : List I → Bool
  | [] => false
  | x::xs => b x ^^ parity b xs

theorem total_append (f : I → P) (xs ys : List I) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,Ab.assoc]
theorem parity_append (b : I → Bool) (xs ys : List I) :
    parity b (xs ++ ys) = (parity b xs ^^ parity b ys) := by
  induction xs with
  | nil => simp [parity]
  | cons a xs ih => simp [parity,ih]
theorem xor_same {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

end FiveSpots

namespace FiveSpots
variable {P : Type} [Ab P] {I : Type}

def Sp : List P → P → Prop
  | [], v => Even v
  | x::xs, v => Sp xs v ∨ Sp xs (x+v)

def Free : List P → Prop
  | [] => True
  | x::xs => ¬Sp xs x ∧ Free xs

def RankLE (P : Type) [Ab P] (r : Nat) := ∀ xs : List P, Free xs → xs.length ≤ r
def Generates (p : I → P) := ∀ v : P, ∃ xs : List I, total p xs = v

theorem Sp.of_even (xs : List P) {v : P} (h : Even v) : Sp xs v := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact Or.inl ih

theorem Sp.add {xs : List P} {a b : P} (ha : Sp xs a) (hb : Sp xs b) :
    Sp xs (a+b) := by
  induction xs generalizing a b with
  | nil => exact Even.add ha hb
  | cons x xs ih =>
    rw [Sp] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ih ha hb)
    · right; rw [show x+(a+b)=a+(x+b) from by ac_rfl]; exact ih ha hb
    · right; rw [← Ab.assoc]; exact ih ha hb
    · left
      have h := ih ha hb
      rw [show (x+a)+(x+b)=(x+x)+(a+b) from by ac_rfl] at h
      have t := ih (Sp.of_even xs (Even.twice x).neg) h
      rwa [← Ab.assoc,Ab.neg_add,Ab.zero_add] at t

theorem Sp.all {p : I → P} (gen : Generates p) {xs : List P}
    (h : ∀ i, Sp xs (p i)) : ∀ x, Sp xs x := by
  intro x
  obtain ⟨ys,rfl⟩ := gen x
  induction ys with
  | nil => exact Sp.of_even xs Even.zero
  | cons i ys ih => exact (h i).add ih

theorem complete {p : I → P} (gen : Generates p) {r : Nat} (bound : RankLE P r)
    (xs : List P) (fr : Free xs) :
    ∃ cs : List I, cs.length + xs.length ≤ r ∧ ∀ x, Sp (cs.map p ++ xs) x := by
  classical
  suffices ∀ n : Nat, ∀ l : List P, Free l → r < l.length + n →
      ∃ cs : List I, cs.length + l.length ≤ r ∧ ∀ x, Sp (cs.map p ++ l) x by
    exact this (r+1) xs fr (by omega)
  intro n
  induction n with
  | zero =>
    intro l h le
    have := bound l h
    omega
  | succ n ih =>
    intro l h le
    by_cases all : ∀ i, Sp l (p i)
    · exact ⟨[],by simpa using bound l h,Sp.all gen all⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp all
    have fr' : Free (p i::l) := ⟨hi,h⟩
    obtain ⟨cs,hcs,w⟩ := ih (p i::l) fr' (by simp; omega)
    refine ⟨cs ++ [i],?_,?_⟩
    · simp at hcs ⊢; omega
    · simpa [List.map_append,List.append_assoc] using w

def Combo : List P → P → Prop
  | [], x => x = 0
  | a::xs, x => ∃ (n : Nat) (y : P), Combo xs y ∧ x = mulN a n + y

theorem Combo.zero (xs : List P) : Combo xs 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ⟨0,0,ih,by simp [mulN]⟩

theorem Combo.add {xs : List P} {a b : P} (ha : Combo xs a) (hb : Combo xs b) :
    Combo xs (a+b) := by
  induction xs generalizing a b with
  | nil => simp [Combo] at ha hb ⊢; simp [ha,hb]
  | cons x xs ih =>
    obtain ⟨m,u,hu,rfl⟩ := ha
    obtain ⟨n,v,hv,rfl⟩ := hb
    exact ⟨m+n,u+v,ih hu hv,by rw [mulN_add];ac_rfl⟩

theorem first_digit {xs : List P} {a : P} (h : Sp xs a) :
    ∃ u w : P, Combo xs u ∧ a = u + dbl w := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨w,hw⟩ := h
    exact ⟨0,w,rfl,by rwa [Ab.zero_add]⟩
  | cons x xs ih =>
    rcases h with h | h
    · obtain ⟨u,w,hu,he⟩ := ih h
      exact ⟨u,w,⟨0,u,hu,by simp [mulN]⟩,he⟩
    · obtain ⟨u,w,hu,he⟩ := ih h
      refine ⟨x+u,w + -x,⟨1,u,hu,by simp [mulN]⟩,?_⟩
      calc
        a = (-x+x)+a := by simp
        _ = -x + (u + dbl w) := by rw [Ab.assoc,he]
        _ = (x+u) + dbl (w + -x) := by
          rw [dbl_add]
          unfold dbl
          rw [show x+u+(w+w+(-x + -x)) = (x + -x) + (-x + (u + (w+w))) from by ac_rfl]
          simp

theorem lift_digits {xs : List P} (span : ∀ x, Sp xs x) (n : Nat) (a : P) :
    ∃ u w : P, Combo xs u ∧ a = u + powTwo n w := by
  induction n generalizing a with
  | zero => exact ⟨0,a,Combo.zero xs,by simp [powTwo]⟩
  | succ n ih =>
    obtain ⟨v,w,hv,ha⟩ := first_digit (span a)
    obtain ⟨u,t,hu,hw⟩ := ih w
    refine ⟨v+dbl u,t,hv.add (hu.add hu),?_⟩
    rw [ha,hw,dbl_add,powTwo,Ab.assoc]

theorem lift_exact {xs : List P} (span : ∀ x, Sp xs x)
    {n : Nat} (kill : ∀ x : P, powTwo n x = 0) (a : P) : Combo xs a := by
  obtain ⟨u,w,hu,ha⟩ := lift_digits span n a
  rwa [ha,kill,add_zero]

end FiveSpots

namespace FiveSpots
variable {P I : Type} [Ab P] (f : I → P) (b : I → Bool)

structure Split (xs us ws : List I) : Prop where
  len : xs.length = us.length + ws.length
  vec : total f xs = total f us + total f ws
  bit : parity b xs = (parity b us ^^ parity b ws)

theorem Split.left {xs us ws : List I} (h : Split f b xs us ws) (i : I) :
    Split f b (i::xs) (i::us) ws := by
  constructor
  · simp only [List.length_cons,h.len]; omega
  · simp only [total,h.vec,Ab.assoc]
  · simp only [parity,h.bit,Bool.xor_assoc]

theorem Split.right {xs us ws : List I} (h : Split f b xs us ws) (i : I) :
    Split f b (i::xs) us (i::ws) := by
  constructor
  · simp only [List.length_cons,h.len]; omega
  · simp only [total,h.vec]; ac_rfl
  · simp only [parity,h.bit]; rw [← Bool.xor_assoc, Bool.xor_comm (b i), Bool.xor_assoc]

theorem split_span (xs : List I) (v : P) (h : Sp (xs.map f) v) :
    ∃ us ws : List I, Split f b xs us ws ∧ Even (total f us + v) := by
  induction xs generalizing v with
  | nil =>
    refine ⟨[],[],⟨rfl,by simp [total],rfl⟩,?_⟩
    rw [total,Ab.zero_add]; exact h
  | cons i xs ih =>
    rcases h with h | h
    · obtain ⟨us,ws,t,e⟩ := ih v h
      exact ⟨us,i::ws,t.right f b i,e⟩
    · obtain ⟨us,ws,t,e⟩ := ih (f i+v) h
      refine ⟨i::us,ws,t.left f b i,?_⟩
      rwa [total,show f i+total f us+v=total f us+(f i+v) from by ac_rfl]

theorem cut (xs : List I) (h : ¬Free (xs.map f)) :
    ∃ us ws : List I, Split f b xs us ws ∧ Even (total f us) ∧ 0 < us.length := by
  classical
  induction xs with
  | nil => exact False.elim (h trivial)
  | cons i xs ih =>
    by_cases hi : Sp (xs.map f) (f i)
    · obtain ⟨us,ws,t,e⟩ := split_span f b xs (f i) hi
      refine ⟨i::us,ws,t.left f b i,?_,by simp⟩
      rwa [total,Ab.comm]
    · obtain ⟨us,ws,t,e,pos⟩ := ih (fun fr => h ⟨hi,fr⟩)
      exact ⟨us,i::ws,t.right f b i,e,pos⟩

def Consistent : Prop := ∀ xs : List I, Even (total f xs) → parity b xs = false

theorem reduce_to_free
    (short : ∀ i xs, Free (xs.map f) → Even (f i + total f xs) →
      (b i ^^ parity b xs) = false) : Consistent f b := by
  classical
  suffices ∀ n : Nat, ∀ l : List I, l.length < n → Even (total f l) →
      parity b l = false from fun xs => this (xs.length+1) xs (by omega)
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl he
    cases l with
    | nil => rfl
    | cons i xs =>
      by_cases fr : Free (xs.map f)
      · exact short i xs fr he
      obtain ⟨us,ws,t,eu,pos⟩ := cut f b xs fr
      have a := t.len
      simp only [List.length_cons] at hl
      have tw := t.right f b i
      rw [tw.vec] at he
      have ew := he.remove eu
      have hu := ih us (by omega) eu
      have hw := ih (i::ws) (by simp; omega) ew
      rw [tw.bit,hu,hw];rfl
end FiveSpots

namespace FiveSpots
variable {P I : Type} [Ab P]

structure PartialSign (R : P → Bool → Prop) : Prop where
  even : ∀ x, Even x → R x false
  add : ∀ x a y b, R x a → R y b → R (x+y) (a ^^ b)
  zero : ∀ b, R 0 b → b = false

def IsSign (χ : P → Bool) : Prop :=
  χ 0 = false ∧ ∀ x y, χ (x+y) = (χ x ^^ χ y)

theorem PartialSign.unique {R : P → Bool → Prop} (h : PartialSign R)
    {x : P} {a b : Bool} (ha : R x a) (hb : R x b) : a = b := by
  have hr := h.add _ _ _ _ (h.add _ _ _ _ ha hb) (h.even _ (Even.twice x).neg)
  rw [add_neg, Bool.xor_false] at hr
  exact xor_same (h.zero _ hr)

def extendAt (R : P → Bool → Prop) (z x : P) (b : Bool) := R x b ∨ R (z+x) b

theorem extend_step {R : P → Bool → Prop} (h : PartialSign R)
    {z : P} (hz : ¬∃ b, R z b) : PartialSign (extendAt R z) := by
  constructor
  · exact fun x he => Or.inl (h.even x he)
  · intro x a y b hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl (h.add _ _ _ _ hx hy)
    · right;rw [show z+(x+y)=x+(z+y) from by ac_rfl];exact h.add _ _ _ _ hx hy
    · right;rw [← Ab.assoc];exact h.add _ _ _ _ hx hy
    · left
      have t := h.add _ _ _ _ hx hy
      rw [show (z+x)+(z+y)=(z+z)+(x+y) from by ac_rfl] at t
      have ht := h.add _ _ _ _ (h.even _ (Even.twice z).neg) t
      rwa [← Ab.assoc,Ab.neg_add,Ab.zero_add,Bool.false_xor] at ht
  · intro b hb
    rcases hb with h0|h0
    · exact h.zero b h0
    · rw [add_zero] at h0
      exact False.elim (hz ⟨b,h0⟩)

theorem extension {r : Nat} (bound : RankLE P r) (R : P → Bool → Prop)
    (h : PartialSign R) :
    ∃ χ : P → Bool, IsSign χ ∧ ∀ x b, R x b → χ x = b := by
  classical
  suffices ∀ n : Nat, ∀ (l : List P) (S : P → Bool → Prop),
      Free l → r < l.length+n → PartialSign S → (∀ x, Sp l x → ∃ b, S x b) →
      ∃ χ : P → Bool, IsSign χ ∧ ∀ x b, S x b → χ x = b by
    exact this (r+1) [] R trivial (by simp) h (fun x hx => ⟨false,h.even x hx⟩)
  intro n
  induction n with
  | zero =>
    intro l S fr sz
    have := bound l fr
    omega
  | succ n ih =>
    intro l S fr sz hs covers
    by_cases all : ∀ x, ∃ b, S x b
    · let χ := fun x => Classical.choose (all x)
      have spec (x : P) : S x (χ x) := Classical.choose_spec (all x)
      refine ⟨χ,⟨hs.zero _ (spec 0),?_⟩,fun x b hx => hs.unique (spec x) hx⟩
      exact fun x y => hs.unique (spec (x+y)) (hs.add _ _ _ _ (spec x) (spec y))
    obtain ⟨z,hz⟩ := Classical.not_forall.mp all
    have fr' : Free (z::l) := ⟨fun hz' => hz (covers z hz'),fr⟩
    have cov (x : P) (h' : Sp (z::l) x) : ∃ b, extendAt S z x b := by
      rcases h' with s|s
      · obtain ⟨a,ha⟩ := covers _ s
        exact ⟨a,Or.inl ha⟩
      · obtain ⟨a,ha⟩ := covers _ s
        exact ⟨a,Or.inr ha⟩
    obtain ⟨χ,hχ,ok⟩ := ih (z::l) (extendAt S z) fr' (by simp;omega) (extend_step hs hz) cov
    exact ⟨χ,hχ,fun x b hx => ok x b (Or.inl hx)⟩

theorem fit_character {r : Nat} (bound : RankLE P r) (f : I → P) (b : I → Bool)
    (ok : Consistent f b) :
    ∃ χ : P → Bool, IsSign χ ∧ ∀ i, χ (f i) = b i := by
  let R := fun x a => ∃ xs : List I, Even (total f xs+x) ∧ parity b xs = a
  have h : PartialSign R := by
    constructor
    · exact fun x he => ⟨[],by simpa only [total,Ab.zero_add] using he,rfl⟩
    · intro x a y c hx hy
      obtain ⟨xs,hxs,rfl⟩ := hx
      obtain ⟨ys,hys,rfl⟩ := hy
      refine ⟨xs++ys,?_,parity_append b xs ys⟩
      rw [total_append,show total f xs+total f ys+(x+y) =
          (total f xs+x)+(total f ys+y) from by ac_rfl]
      exact hxs.add hys
    · intro a ha
      obtain ⟨xs,he,rfl⟩ := ha
      rw [add_zero] at he
      exact ok xs he
  obtain ⟨χ,hχ,ext⟩ := extension bound R h
  refine ⟨χ,hχ,fun i => ext _ _ ⟨[i],?_,by simp [parity]⟩⟩
  simpa [total] using Even.twice (f i)
end FiveSpots

namespace FiveSpots
variable {P O F I : Type} [Ab P] [Ab O]

structure Data (F P O : Type) where
  p : F → P
  o : F → O
  bit : F → Bool

namespace Data
variable (D : Data F P O)

def Tests (K : Nat) : Prop :=
  ∀ w : List F, w.length ≤ K → total D.p w = 0 → total D.o w = 0 →
    parity D.bit w = false

def Packed (k : Nat) (v : P) (b : Bool) : Prop :=
  ∃ w : List F, w.length = 2*k ∧ total D.p w = v ∧ total D.o w = 0 ∧ parity D.bit w = b

theorem join {k l : Nat} {v u : P} {b c : Bool}
    (x : D.Packed k v b) (y : D.Packed l u c) :
    D.Packed (k+l) (v+u) (b ^^ c) := by
  obtain ⟨s,ns,ps,os,bs⟩ := x
  obtain ⟨t,nt,pt,ot,bt⟩ := y
  refine ⟨s++t,?_,?_,?_,?_⟩
  · rw [List.length_append,ns,nt];omega
  · rw [total_append,ps,pt]
  · rw [total_append,os,ot,add_zero]
  · rw [parity_append,bs,bt]

theorem assemble (axis base : I → P) (color : I → Bool)
    (step : ∀ i n, D.Packed 1 (base i + dbl (mulN (axis i) n)) (color i))
    (xs : List I) (w : P) (c : Combo (xs.map axis) w) :
    D.Packed xs.length (total base xs + dbl w) (parity color xs) := by
  induction xs generalizing w with
  | nil =>
    have hw : w = 0 := c
    exact ⟨[],rfl,by simp [total,hw],rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨n,v,hv,rfl⟩ := c
    have hh := D.join (step i n) (ih v hv)
    rw [List.length_cons,Nat.add_comm xs.length 1,total,dbl_add,parity]
    rw [show base i + total base xs + (dbl (mulN (axis i) n) + dbl v) =
       (base i + dbl (mulN (axis i) n)) + (total base xs + dbl v) from by ac_rfl]
    exact hh

theorem split_combo {xs ys : List P} {w : P} (h : Combo (xs ++ ys) w) :
    ∃ a b : P, Combo xs a ∧ Combo ys b ∧ w = a+b := by
  induction xs generalizing w with
  | nil => exact ⟨0,w,rfl,h,(Ab.zero_add w).symm⟩
  | cons x xs ih =>
    obtain ⟨n,u,hc,rfl⟩ := h
    obtain ⟨a,b,ha,hb,rfl⟩ := ih hc
    exact ⟨mulN x n+a,b,⟨n,a,ha,rfl⟩,hb,(Ab.assoc _ _ _).symm⟩

theorem corrections (step : ∀ i n, D.Packed 1 (dbl (mulN (D.p i) n)) false)
    (xs : List F) (w : P) (c : Combo (xs.map D.p) w) :
    D.Packed xs.length (dbl w) false := by
  have aux := D.assemble D.p (fun _ => 0) (fun _ => false)
    (fun i n => by rw [Ab.zero_add];exact step i n) xs w c
  have z1 (ys : List F) : total (P := P) (fun _ => 0) ys = 0 := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [total,ih]
  have z2 (ys : List F) : parity (fun _ => false) ys = false := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [parity,ih]
  rwa [z1,z2,Ab.zero_add] at aux

theorem lift_word {n r : Nat} (bound : RankLE P r)
    (kill : ∀ x : P, powTwo n x = 0) (gen : Generates D.p)
    (f : I → P) (b : I → Bool)
    (odd : ∀ i m, D.Packed 1 (f i + dbl (mulN (f i) m)) (b i))
    (even : ∀ i m, D.Packed 1 (dbl (mulN (D.p i) m)) false)
    (i : I) (xs : List I) (fr : Free (xs.map f))
    (he : Even (f i + total f xs)) :
    ∃ w : List F, w.length ≤ 2*r+2 ∧ total D.p w = 0 ∧ total D.o w = 0 ∧
        parity D.bit w = (b i ^^ parity b xs) := by
  obtain ⟨cs,sz,span⟩ := complete gen bound (xs.map f) fr
  rw [List.length_map] at sz
  obtain ⟨a,ha⟩ := he
  obtain ⟨u,v,hu,hv,h⟩ := split_combo (lift_exact span kill (-a))
  have first := odd i 0
  rw [mulN,dbl_zero,add_zero] at first
  have body := D.assemble f f b odd xs v hv
  have extra := D.corrections even cs u hu
  have whole := D.join first (D.join body extra)
  have cancelAll : f i + (total f xs + dbl v + dbl u) = 0 := by
    calc
      _ = (f i + total f xs) + (dbl u + dbl v) := by ac_rfl
      _ = 0 := by rw [ha,← dbl_add,← h,← dbl_add,add_neg,dbl_zero]
  rw [cancelAll,Bool.xor_false] at whole
  obtain ⟨w,hw,pw,ow,bw⟩ := whole
  exact ⟨w,by omega,pw,ow,bw⟩

theorem fit {n r : Nat} (bound : RankLE P r)
    (kill : ∀ x : P, powTwo n x = 0) (gen : Generates D.p)
    (test : D.Tests (2*r+2)) (f : I → P) (b : I → Bool)
    (odd : ∀ i m, D.Packed 1 (f i + dbl (mulN (f i) m)) (b i))
    (even : ∀ i m, D.Packed 1 (dbl (mulN (D.p i) m)) false) :
    ∃ χ : P → Bool, IsSign χ ∧ ∀ i, χ (f i) = b i := by
  apply fit_character bound f b
  apply reduce_to_free
  intro i xs fr he
  obtain ⟨w,hw,pw,ow,bw⟩ := D.lift_word bound kill gen f b odd even i xs fr he
  exact bw.symm.trans (test w hw pw ow)

end Data
end FiveSpots

namespace FiveSpots.Data
variable {P O F : Type} [Ab P] [Ab O] (D : Data F P O)

def Symmetric : Prop :=
  ∀ i, ∃ j, D.p j = -D.p i ∧ D.o j = -D.o i ∧ D.bit j = D.bit i

def Stable : Prop := ∀ i m, ∃ j, D.p j = D.p i + dbl (mulN (D.p i) m) ∧
    D.o j = D.o i ∧ D.bit j = D.bit i

def Edge := { t : F × F // D.o t.1 = D.o t.2 }
def delta (t : D.Edge) := D.p t.val.1 + -D.p t.val.2
def label (t : D.Edge) := D.bit t.val.1 ^^ D.bit t.val.2

theorem difference (neg : D.Symmetric) (i j : F) (h : D.o i = D.o j) :
    D.Packed 1 (D.p i + -D.p j) (D.bit i ^^ D.bit j) := by
  obtain ⟨k,hp,ho,hb⟩ := neg j
  exact ⟨[i,k],rfl,by simp [total,hp],by simp [total,ho,h],by simp [parity,hb]⟩

theorem even_pair (neg : D.Symmetric) (unit : D.Stable) (i : F) (m : Nat) :
    D.Packed 1 (dbl (mulN (D.p i) m)) false := by
  obtain ⟨j,hp,ho,hb⟩ := unit i m
  have h := D.difference neg j i ho
  rw [hp,hb,Bool.xor_self,Ab.comm (D.p i),Ab.assoc,add_neg,add_zero] at h
  exact h

theorem odd_pair (neg : D.Symmetric) (unit : D.Stable) (t : D.Edge) (m : Nat) :
    D.Packed 1 (D.delta t + dbl (mulN (D.delta t) m)) (D.label t) := by
  obtain ⟨⟨i,j⟩,he⟩ := t
  change D.o i = D.o j at he
  obtain ⟨s,sp,so,sb⟩ := unit i m
  obtain ⟨u,up,uo,ub⟩ := unit j m
  have h := D.difference neg s u (so.trans (he.trans uo.symm))
  rw [sp,up,sb,ub,neg_sum] at h
  change D.Packed 1 (D.p i + -D.p j + dbl (mulN (D.p i + -D.p j) m))
    (D.bit i ^^ D.bit j)
  rw [mulN_sum,mulN_neg,dbl_add,show dbl (-mulN (D.p j) m) =
       -dbl (mulN (D.p j) m) from (neg_sum _ _).symm]
  rw [show D.p i + -D.p j + (dbl (mulN (D.p i) m) + -dbl (mulN (D.p j) m)) =
       D.p i + dbl (mulN (D.p i) m) + (-D.p j + -dbl (mulN (D.p j) m)) by ac_rfl]
  exact h

def Aligned (χ : P → Bool) : Prop :=
  ∀ i j, D.o i = D.o j → (D.bit i ^^ χ (D.p i)) = (D.bit j ^^ χ (D.p j))

theorem parity_lemma {r n : Nat} (bound : RankLE P r)
    (kill : ∀ x : P, powTwo n x = 0) (gen : Generates D.p)
    (neg : D.Symmetric) (unit : D.Stable) (test : D.Tests (2*r+2)) :
    ∃ χ : P → Bool, IsSign χ ∧ D.Aligned χ := by
  obtain ⟨χ,hχ,fit⟩ := D.fit bound kill gen test D.delta D.label
    (D.odd_pair neg unit) (D.even_pair neg unit)
  have hn (x : P) : χ (-x) = χ x := by
    apply xor_same
    rw [← hχ.2,Ab.neg_add,hχ.1]
  refine ⟨χ,hχ,?_⟩
  intro i j same
  have key := fit ⟨(i,j),same⟩
  change χ (D.p i + -D.p j) = (D.bit i ^^ D.bit j) at key
  rw [hχ.2,hn] at key
  revert key
  cases D.bit i <;> cases D.bit j <;> cases χ (D.p i) <;> cases χ (D.p j) <;> decide

end FiveSpots.Data

namespace FiveSpots
variable {P : Type} [Ab P]

theorem Sp.prepend (xs : List P) {ys : List P} {v : P} (h : Sp ys v) :
    Sp (xs++ys) v := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih

theorem Sp.insert (xs : List P) (x : P) {ys : List P} {v : P} (h : Sp (xs++ys) v) :
    Sp (xs++(x::ys)) v := by
  induction xs generalizing v with
  | nil => exact Or.inl h
  | cons u xs ih =>
    rcases h with h|h
    · exact Or.inl (ih h)
    · exact Or.inr (ih h)

theorem Sp.erase_head {a v : P} {l : List P} (h : Sp (a::l) v) (ha : Sp l a) :
    Sp l v := by
  rcases h with h|h
  · exact h
  have hu := ha.add h
  rw [← Ab.assoc] at hu
  have hv := (Sp.of_even l (Even.twice a).neg).add hu
  rwa [← Ab.assoc,Ab.neg_add,Ab.zero_add] at hv

theorem exchange (x : P) (l base : List P) (missing : ¬ Sp base x)
    (found : Sp (l++base) x) :
    ∃ zs : List P, zs.length + 1 = l.length ∧
      ∀ v, Sp (l++base) v → Sp (zs ++ (x::base)) v := by
  classical
  induction l with
  | nil => exact False.elim (missing found)
  | cons a l ih =>
    by_cases tail : Sp (l++base) x
    · obtain ⟨zs,sz,rep⟩ := ih tail
      refine ⟨a::zs,by simp [sz],?_⟩
      intro v h
      rcases h with h|h
      · exact Or.inl (rep _ h)
      · exact Or.inr (rep _ h)
    have ax : Sp (l++base) (a+x) := (show Sp (l++base) x ∨ Sp (l++base) (a+x) from found).resolve_left tail
    have hx : Sp (x::base) x := Or.inr (Sp.of_even _ (Even.twice x))
    have ha := (Sp.prepend l hx).add (Sp.insert l x ax)
    rw [show x+(a+x) = (x+x)+a from by ac_rfl] at ha
    have ha' := (Sp.of_even _ (Even.twice x).neg).add ha
    rw [← Ab.assoc,Ab.neg_add,Ab.zero_add] at ha'
    refine ⟨l,rfl,?_⟩
    intro v h
    exact Sp.erase_head (a := a) (Sp.insert (a::l) x h) ha'

theorem swap_in (gs l : List P) (span : ∀ x, Sp gs x) (fr : Free l) :
    ∃ zs : List P, zs.length + l.length = gs.length ∧ ∀ x, Sp (zs++l) x := by
  induction l with
  | nil => exact ⟨gs,by simp,by simpa using span⟩
  | cons a l ih =>
    obtain ⟨zs,sz,sp⟩ := ih fr.2
    obtain ⟨us,hu,cov⟩ := exchange a zs l fr.1 (sp a)
    exact ⟨us,by simp;omega,fun v => cov v (sp v)⟩

theorem rank_bound {r : Nat} {gs : List P} (le : gs.length ≤ r)
    (span : ∀ x, Sp gs x) : RankLE P r := by
  intro l fr
  obtain ⟨zs,sz,_⟩ := swap_in gs l span fr
  omega

theorem Sp.head (a : P) (l : List P) : Sp (a::l) a := Or.inr (Sp.of_even _ (Even.twice a))

theorem Sp.multiple {x : P} {xs : List P} (h : Sp xs x) (n : Nat) : Sp xs (mulN x n) := by
  induction n with
  | zero => exact Sp.of_even _ Even.zero
  | succ n ih => exact ih.add h

theorem Combo.sp {gs : List P} {x : P} (hc : Combo gs x) : Sp gs x := by
  induction gs generalizing x with
  | nil => have hx : x = 0 := hc; rw [hx]; exact Even.zero
  | cons a gs ih =>
    obtain ⟨n,y,hy,rfl⟩ := hc
    exact ((Sp.head a gs).multiple n).add (Or.inl (ih hy))

theorem rank_of_generators {r : Nat} {gs : List P} (le : gs.length ≤ r)
    (gen : ∀ x, Combo gs x) : RankLE P r :=
  rank_bound le (fun x => (gen x).sp)

end FiveSpots

namespace FiveSpots
variable {P O F : Type} [Ab P] [Ab O]

theorem mulN_mul (x : P) (a b : Nat) : mulN x (a*b) = mulN (mulN x a) b := by
  induction b with
  | zero => simp [mulN]
  | succ b ih => rw [Nat.mul_succ,mulN_add,ih,mulN]

theorem mulN_zero (k : Nat) : mulN (0 : P) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mulN,ih]

theorem mulN_two_pow (x : P) (n : Nat) : mulN x (2^n) = powTwo n x := by
  induction n with
  | zero => simp [mulN,powTwo]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,mulN_add,ih,powTwo,dbl]

theorem invert_odd {M : Nat} (odd : M % 2 = 1) (n : Nat) :
    ∃ k t : Nat, M*k = 1 + 2^n*t := by
  induction n with
  | zero =>
    refine ⟨1,M-1,?_⟩
    simp;omega
  | succ n ih =>
    obtain ⟨k,t,h⟩ := ih
    by_cases even : t % 2 = 0
    · refine ⟨k,t/2,?_⟩
      rw [h, Nat.pow_succ, Nat.mul_assoc (2^n), show 2*(t/2) = t by omega]
    · refine ⟨k+2^n,(t+M)/2,?_⟩
      rw [Nat.mul_add,h,Nat.mul_comm M (2^n),Nat.add_assoc,← Nat.mul_add,
          Nat.pow_succ,Nat.mul_assoc (2^n),show 2*((t+M)/2)=t+M by omega]

theorem multiplier_unit (n M l : Nat) :
    Nat.Coprime (1 + 2 * (M*l)) (2^n * M) := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.pow_right
    unfold Nat.Coprime
    rw [Nat.gcd_add_mul_left_left,Nat.gcd_one_left]
  · unfold Nat.Coprime
    rw [show 2*(M*l)=M*(2*l) by ac_rfl,Nat.gcd_add_mul_left_left,Nat.gcd_one_left]

theorem modified (x : P) (l : Nat) : mulN x (1+2*l) = x+dbl (mulN x l) := by
  rw [Nat.two_mul,mulN_add,mulN_add,dbl]
  simp [mulN]

theorem negative_unit {N : Nat} (pos : 0 < N) : Nat.Coprime (N-1) N := by
  have h : N = N-1 + 1 := by omega
  unfold Nat.Coprime
  calc
    Nat.gcd (N-1) N = Nat.gcd (N-1) (1+1*(N-1)) := by
      congr 1; omega
    _ = 1 := by rw [Nat.gcd_add_mul_right_right,Nat.gcd_one_right]

theorem negative_action {N : Nat} (pos : 0 < N) {x : P} (kill : mulN x N = 0) :
    mulN x (N-1) = -x := by
  apply neg_unique
  rw [Ab.comm]
  change mulN x (N-1+1) = 0
  rw [Nat.sub_add_cancel pos,kill]

namespace Data
variable (D : Data F P O)

def UnitOrbit (N : Nat) : Prop := ∀ i k, Nat.Coprime k N →
  ∃ j, D.p j = mulN (D.p i) k ∧ D.o j = mulN (D.o i) k ∧ D.bit j = D.bit i

theorem symmetric_of_units {n M : Nat} (odd : M % 2 = 1)
    (kp : ∀ x : P, powTwo n x = 0) (ko : ∀ y : O, mulN y M = 0)
    (units : D.UnitOrbit (2^n*M)) : D.Symmetric := by
  have pos : 0 < 2^n*M := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  intro i
  obtain ⟨j,hp,ho,hb⟩ := units i _ (negative_unit pos)
  have hp0 : mulN (D.p i) (2^n*M) = 0 := by
    rw [mulN_mul,mulN_two_pow,kp,mulN_zero]
  have ho0 : mulN (D.o i) (2^n*M) = 0 := by
    rw [Nat.mul_comm,mulN_mul,ko,mulN_zero]
  exact ⟨j,hp.trans (negative_action pos hp0),ho.trans (negative_action pos ho0),hb⟩

theorem stable_of_units {n M : Nat} (odd : M % 2 = 1)
    (kp : ∀ x : P, powTwo n x = 0) (ko : ∀ y : O, mulN y M = 0)
    (units : D.UnitOrbit (2^n*M)) : D.Stable := by
  intro i m
  obtain ⟨k,t,hk⟩ := invert_odd odd n
  obtain ⟨j,hp,ho,hb⟩ := units i _ (multiplier_unit n M (k*m))
  refine ⟨j,?_,?_,hb⟩
  · have adjust : M*(k*m) = m + 2^n*(t*m) := by
      rw [← Nat.mul_assoc,hk,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    rw [hp,modified,adjust,mulN_add,mulN_mul (D.p i) (2^n),mulN_two_pow,kp,
        mulN_zero,add_zero]
  · rw [ho,modified,mulN_mul,ko,mulN_zero,dbl_zero,add_zero]

theorem parity_from_units {r n M : Nat} {gs : List P}
    (size : gs.length ≤ r) (basis : ∀ x, Combo gs x)
    (odd : M % 2 = 1) (kp : ∀ x : P, powTwo n x = 0)
    (ko : ∀ y : O, mulN y M = 0) (gen : Generates D.p)
    (units : D.UnitOrbit (2^n*M)) (tests : D.Tests (2*r+2)) :
    ∃ χ : P → Bool, IsSign χ ∧ D.Aligned χ :=
  D.parity_lemma (rank_of_generators size basis) kp gen
    (D.symmetric_of_units odd kp ko units) (D.stable_of_units odd kp ko units) tests

end Data
end FiveSpots

namespace FiveSpots
variable {O X R I : Type} [Ab X]

class Coeff (R : Type) extends Ab R, Mul R where
  mul_comm (a b : R) : a*b = b*a
  distrib (a b c : R) : (a+b)*c = a*c+b*c

variable [Coeff R]

theorem mul_zero_left (x : R) : 0*x = 0 := by
  have h := Coeff.distrib 0 0 x
  rw [add_zero] at h
  calc
    0*x = -(0*x)+(0*x)+(0*x) := by simp
    _ = 0 := by rw [Ab.assoc,← h,Ab.neg_add]

theorem neg_mul (x y : R) : (-x)*y = -(x*y) := by
  apply neg_unique
  rw [← Coeff.distrib,add_neg,mul_zero_left]

theorem neg_neg {A : Type} [Ab A] (x : A) : -(-x) = x :=
  (neg_unique (Ab.neg_add x)).symm

theorem square_neg (x : R) : (-x)*(-x) = x*x := by
  rw [neg_mul,Coeff.mul_comm x,neg_mul,neg_neg]

theorem square_add (x y : R) :
    (x+y)*(x+y) = x*x + dbl (x*y) + y*y := by
  rw [Coeff.distrib,Coeff.mul_comm x (x+y),Coeff.mul_comm y (x+y),
    Coeff.distrib,Coeff.distrib,Coeff.mul_comm y x]
  unfold dbl;ac_rfl

theorem total_zero {A : Type} [Ab A] (l : List I) : total (fun _ => (0 : A)) l = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]

theorem total_add {A : Type} [Ab A] (f g : I → A) (l : List I) :
    total (fun i => f i + g i) l = total f l + total g l := by
  induction l with
  | nil => simp [total]
  | cons i is ih => simp only [total,ih];ac_rfl

theorem add_eq_zero {x y : X} (h : x + -y = 0) : x = y := by
  calc
    x = x + (-y+y) := by simp
    _ = y := by rw [← Ab.assoc,h,Ab.zero_add]

theorem dbl_injective {M : Nat} (odd : M % 2 = 1)
    (kill : ∀ x : X, mulN x M = 0) {x y : X} (h : dbl x = dbl y) : x = y := by
  have hh : dbl (x + -y) = 0 := by
    rw [dbl_add,show dbl (-y) = -dbl y from (neg_sum _ _).symm,h,add_neg]
  have ht := kill (x + -y)
  rw [show M = 1+2*(M/2) by omega,modified] at ht
  have hd (m : Nat) : dbl (mulN (x + -y) m) = 0 := by
    change mulN (x + -y) m + mulN (x + -y) m = 0
    rw [← mulN_sum,show x + -y + (x + -y) = 0 from hh,mulN_zero]
  rw [hd,add_zero] at ht
  exact add_eq_zero ht

structure Table (X O R : Type) [Ab X] [Coeff R] where
  keys : List O
  wave : O → X → R
  scale : R
  scale_inj : ∀ m n : Nat, mulN scale m = mulN scale n → m = n
  char : ∀ a x y, wave a x * wave a y = wave a (x+y)
  orth_zero : total (fun a => wave a 0) keys = scale
  orth_other : ∀ z, z ≠ 0 → total (fun a => wave a z) keys = 0

namespace Table
variable (T : Table X O R)

def spectrum (xs : List X) (a : O) := total (T.wave a) xs
def score (v : O → R) (x : X) :=
  total (fun a => v a * T.wave a (-(dbl x))) T.keys

theorem score_zero (x : X) : T.score (fun _ => 0) x = 0 := by
  simp only [score,mul_zero_left,total_zero]

theorem score_add (v w : O → R) (x : X) :
    T.score (fun a => v a+w a) x = T.score v x + T.score w x := by
  simp only [score,Coeff.distrib,total_add]

theorem score_wave (u x : X) :
    T.score (fun a => T.wave a u) x =
      total (fun a => T.wave a (u + -(dbl x))) T.keys := by simp only [score,T.char]

theorem cross (y : X) (ys : List X) (x : X) :
    ∃ n : Nat, T.score (fun a => T.wave a y * T.spectrum ys a) x = mulN T.scale n := by
  classical
  induction ys with
  | nil =>
    refine ⟨0,?_⟩
    simp only [spectrum,total,Coeff.mul_comm (T.wave _ y) 0,mul_zero_left,T.score_zero,mulN]
  | cons z zs ih =>
    obtain ⟨n,hn⟩ := ih
    have decomp (a : O) : T.wave a y * T.spectrum (z::zs) a =
        T.wave a (y+z) + T.wave a y * T.spectrum zs a := by
      change T.wave a y * (T.wave a z + T.spectrum zs a) = _
      rw [Coeff.mul_comm,Coeff.distrib,Coeff.mul_comm (T.wave a z),T.char,
        Coeff.mul_comm (T.spectrum zs a)]
    simp only [decomp,T.score_add,hn,T.score_wave]
    by_cases h : y+z + -(dbl x) = 0
    · refine ⟨n+1,?_⟩
      rw [h,T.orth_zero,mulN,Ab.comm]
    · exact ⟨n,by rw [T.orth_other _ h,Ab.zero_add]⟩

def squareScore (xs : List X) (x : X) :=
  T.score (fun a => T.spectrum xs a * T.spectrum xs a) x

theorem expand (y : X) (ys : List X) (x : X) :
    T.squareScore (y::ys) x =
      T.score (fun a => T.wave a (dbl y)) x +
      dbl (T.score (fun a => T.wave a y * T.spectrum ys a) x) +
      T.squareScore ys x := by
  have decomp (a : O) : T.spectrum (y::ys) a * T.spectrum (y::ys) a =
      T.wave a (dbl y) + (T.wave a y * T.spectrum ys a + T.wave a y * T.spectrum ys a)
      + T.spectrum ys a * T.spectrum ys a := by
    change (T.wave a y + T.spectrum ys a) * (T.wave a y + T.spectrum ys a) = _
    rw [square_add,T.char];rfl
  simp only [squareScore,decomp,T.score_add]
  rfl

theorem diagonal [DecidableEq X] {M : Nat} (odd : M % 2 = 1)
    (kill : ∀ x : X, mulN x M = 0) (y x : X) :
    T.score (fun a => T.wave a (dbl y)) x = mulN T.scale (if x = y then 1 else 0) := by
  rw [T.score_wave]
  by_cases h : x = y
  · subst x
    rw [add_neg,T.orth_zero];simp [mulN]
  · have hn : dbl y + -(dbl x) ≠ 0 :=
      fun he => h (dbl_injective odd kill (add_eq_zero he)).symm
    rw [T.orth_other _ hn,ite_eq_right h];rfl

theorem count_parity [DecidableEq X] {M : Nat} (odd : M % 2 = 1)
    (kill : ∀ x : X, mulN x M = 0) (xs : List X) (nd : xs.Nodup) (x : X) :
    ∃ k : Nat, T.squareScore xs x = mulN T.scale ((if x ∈ xs then 1 else 0) + 2*k) := by
  induction xs with
  | nil =>
    refine ⟨0,?_⟩
    simp [squareScore,spectrum,total,mul_zero_left,score_zero,mulN]
  | cons y ys ih =>
    obtain ⟨notin,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨k,hk⟩ := ih nt
    obtain ⟨m,hm⟩ := T.cross y ys x
    refine ⟨m+k,?_⟩
    rw [T.expand,T.diagonal odd kill,hm,hk,dbl,
        ← mulN_add,← mulN_add,← mulN_add]
    congr 1
    by_cases he : x = y
    · subst y; simp [notin];omega
    · simp [he];omega

theorem signs_determine {M : Nat} (odd : M % 2 = 1)
    (kill : ∀ x : X, mulN x M = 0) {xs ys : List X}
    (nx : xs.Nodup) (ny : ys.Nodup)
    (signs : ∀ a, T.spectrum ys a = T.spectrum xs a ∨
      T.spectrum ys a = -T.spectrum xs a) :
    ∀ x, x ∈ xs ↔ x ∈ ys := by
  classical
  have eq : (fun a => T.spectrum ys a * T.spectrum ys a) =
      (fun a => T.spectrum xs a * T.spectrum xs a) := by
    funext a
    rcases signs a with h|h
    · rw [h]
    · rw [h,square_neg]
  intro x
  have hs : T.squareScore ys x = T.squareScore xs x := by rw [squareScore,squareScore,eq]
  obtain ⟨k,hk⟩ := T.count_parity odd kill xs nx x
  obtain ⟨m,hm⟩ := T.count_parity odd kill ys ny x
  rw [hk,hm] at hs
  have h := T.scale_inj _ _ hs
  by_cases a : x ∈ xs <;> by_cases b : x ∈ ys <;> simp [a,b] at h ⊢ <;> omega

end Table
end FiveSpots

namespace FiveSpots
variable {P O F X Y R : Type} [Ab P] [Ab O] [Ab X] [Coeff R]

def flip (b : Bool) (z : R) := if b then -z else z

theorem fold_flip (l : List F) (s : F → Bool) (w : F → R) (b : Bool)
    (same : ∀ i, i ∈ l → s i = b) :
    total (fun i => flip (s i) (w i)) l = flip b (total w l) := by
  induction l with
  | nil =>
    have nz : -(0 : R) = 0 := (neg_unique (Ab.zero_add 0)).symm
    cases b <;> simp [total,flip,nz]
  | cons i l ih =>
    have ht := ih (fun j hj => same j (List.mem_cons_of_mem _ hj))
    rw [total,total,ht,same i (by simp)]
    cases b <;> simp [flip,neg_sum]

namespace Data
variable (D : Data F P O)

omit [Ab P] [Ab O] in
theorem aligned_slice {χ : P → Bool} (h : D.Aligned χ) (a : O) :
    ∃ b : Bool, ∀ i, D.o i = a → (D.bit i ^^ χ (D.p i)) = b := by
  by_cases seen : ∃ i, D.o i = a
  · obtain ⟨i,hi⟩ := seen
    exact ⟨D.bit i ^^ χ (D.p i),fun j hj => h j i (hj.trans hi.symm)⟩
  · exact ⟨false,fun j hj => False.elim (seen ⟨j,hj⟩)⟩

theorem recover_slices {r n M : Nat} {gs : List P}
    (size : gs.length ≤ r) (basis : ∀ x, Combo gs x)
    (odd : M % 2 = 1) (kp : ∀ x : P, powTwo n x = 0)
    (ko : ∀ y : O, mulN y M = 0) (gen : Generates D.p)
    (units : D.UnitOrbit (2^n*M)) (tests : D.Tests (2*r+2))
    (T : Table X O R) (kx : ∀ x : X, mulN x M = 0)
    (rows : O → List F) (key : ∀ a i, i ∈ rows a → D.o i = a)
    (weight : Y → F → R)
    (xs : Y → List X) (ys : (P → Bool) → Y → List X)
    (nx : ∀ y, (xs y).Nodup) (ny : ∀ χ, IsSign χ → ∀ y, (ys χ y).Nodup)
    (hx : ∀ y a, T.spectrum (xs y) a = total (weight y) (rows a))
    (hy : ∀ χ, IsSign χ → ∀ y a, T.spectrum (ys χ y) a =
        total (fun i => flip (D.bit i ^^ χ (D.p i)) (weight y i)) (rows a)) :
    ∃ χ : P → Bool, IsSign χ ∧ ∀ y x, x ∈ xs y ↔ x ∈ ys χ y := by
  obtain ⟨χ,sg,al⟩ := D.parity_from_units size basis odd kp ko gen units tests
  refine ⟨χ,sg,fun y => T.signs_determine odd kx (nx y) (ny χ sg y) ?_⟩
  intro a
  obtain ⟨b,hb⟩ := D.aligned_slice al a
  rw [hy χ sg,hx,fold_flip (rows a) (fun i => D.bit i ^^ χ (D.p i)) (weight y) b
      (fun i hi => hb i (key a i hi))]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

end Data
end FiveSpots

namespace FiveSpots.Fourier
variable {X Γ R I A : Type} [Ab X] [Ab Γ] [Coeff R]

omit [Ab X] in
theorem interchange (f : X → X → R) (us vs : List X) :
    total (fun u => total (f u) vs) us =
      total (fun v => total (fun u => f u v) us) vs := by
  induction us with
  | nil => simp only [total,total_zero]
  | cons u us ih => simp only [total,ih,total_add]

theorem total_mul (a : R) (f : I → R) (xs : List I) :
    a * total f xs = total (fun x => a * f x) xs := by
  induction xs with
  | nil => rw [total,total,Coeff.mul_comm,mul_zero_left]
  | cons x xs ih =>
    rw [total,total,Coeff.mul_comm,Coeff.distrib,Coeff.mul_comm (f x),
        Coeff.mul_comm (total f xs),ih]

variable [OfNat R 1]

class Law (R : Type) [Coeff R] [OfNat R 1] : Prop where
  assoc (x y z : R) : x*y*z = x*(y*z)
  one (x : R) : 1*x = x
  cancel {x y z : R} : x ≠ 0 → x*y = x*z → y = z

structure System (X Γ R : Type) [Ab X] [Ab Γ] [Coeff R] [OfNat R 1] where
  sites : List X
  invariant_sum : ∀ (x : X) (f : X → R), total (fun t => f (x+t)) sites = total f sites
  positive_size : total (fun _ => (1 : R)) sites ≠ 0
  wave : Γ → X → R
  spatial : ∀ a x y, wave a (x+y) = wave a x * wave a y
  spectral : ∀ a b x, wave (a+b) x = wave a x * wave b x
  trivial : ∀ x, wave 0 x = 1

def prod (f : I → R) : List I → R
  | [] => 1
  | i::is => f i * prod f is

def readings (f : X → R) (x : X) (ts : List X) :=
  prod (fun t => f (x+t)) ts

namespace System
variable (T : System X Γ R)

def deck (f : X → R) (ts : List X) : R :=
  total (fun x => readings f x ts) T.sites

def EqualData (K : Nat) (f g : X → R) : Prop :=
  ∀ ts : List X, 1 ≤ ts.length → ts.length ≤ K → T.deck f ts = T.deck g ts

def ft (f : X → R) (a : Γ) : R :=
  total (fun t => f t * T.wave a t) T.sites

def weighted (f : X → R) (a : Γ) (ts : List X) : R :=
  total (fun x => T.wave a (-x) * readings f x ts) T.sites

variable [Law R]
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

theorem right_one (x : R) : x*1 = x := by rw [Coeff.mul_comm,Law.one]

theorem shift (f : X → R) (a : Γ) (x : X) :
    total (fun t => T.wave a t * f (x+t)) T.sites = T.wave a (-x) * T.ft f a := by
  rw [ft,← T.invariant_sum x (fun t => f t * T.wave a t),total_mul]
  apply congrArg (fun h => total h T.sites)
  funext t
  change T.wave a t * f (x+t) = T.wave a (-x) * (f (x+t) * T.wave a (x+t))
  rw [Coeff.mul_comm (f (x+t)),← Law.assoc,← T.spatial,← Ab.assoc,Ab.neg_add,Ab.zero_add]

theorem pull (f : X → R) (a b : Γ) (p : R) (ts : List X) :
    total (fun t => T.wave a t * (p * T.weighted f b (t::ts))) T.sites =
      (T.ft f a * p) * T.weighted f (a+b) ts := by
  have h (t : X) : T.wave a t * (p * T.weighted f b (t::ts)) =
      total (fun x => (p * (T.wave b (-x) * readings f x ts)) *
        (T.wave a t * f (x+t))) T.sites := by
    unfold weighted
    rw [total_mul p, total_mul]
    apply congrArg (fun u => total u T.sites)
    funext x
    change T.wave a t * (p * (T.wave b (-x) * (f (x+t) * readings f x ts))) = _
    ac_rfl
  simp only [h]
  rw [interchange (fun t x => (p * (T.wave b (-x) * readings f x ts)) *
    (T.wave a t * f (x+t))),weighted,total_mul]
  apply congrArg (fun u => total u T.sites)
  funext x
  rw [← total_mul (p * (T.wave b (-x) * readings f x ts)) (fun t => T.wave a t * f (x+t)),
    T.shift,T.spectral]
  ac_rfl

theorem transform {K : Nat} {f g : X → R} (same : T.EqualData K f g)
    (s : I → Γ) (w : List I) (ts : List X) (len : w.length + ts.length ≤ K) :
    prod (fun i => T.ft f (s i)) w * T.weighted f (total s w) ts =
    prod (fun i => T.ft g (s i)) w * T.weighted g (total s w) ts := by
  induction w generalizing ts with
  | nil =>
    simp only [prod,total,Law.one,weighted,T.trivial]
    cases ts with
    | nil => rfl
    | cons t ts => exact same _ (by simp) (by simpa using len)
  | cons i w ih =>
    have point (t : X) := ih (t::ts) (by simp only [List.length_cons] at *;omega)
    have H := congrArg (fun h : X → R => total (fun t => T.wave (s i) t * h t) T.sites)
      (funext point)
    simp only [T.pull] at H
    exact H

theorem zero_sum_products {K : Nat} {f g : X → R} (same : T.EqualData K f g)
    (s : I → Γ) (w : List I) (len : w.length ≤ K) (zero : total s w = 0) :
    prod (fun i => T.ft f (s i)) w = prod (fun i => T.ft g (s i)) w := by
  have H := T.transform same s w [] len
  simp only [zero,weighted,T.trivial,readings,prod,Law.one] at H
  rw [Coeff.mul_comm, Coeff.mul_comm (prod _ w)] at H
  exact Law.cancel T.positive_size H
end System

def Relations {Γ A I : Type} [Ab Γ] [Ab A] (K : Nat) (s : I → Γ) (ρ : I → A) : Prop :=
  ∀ w : List I, w.length ≤ K → total s w = 0 → total ρ w = 0

variable [Ab A]

structure Encoding (A R : Type) [Ab A] [Coeff R] [OfNat R 1] where
  val : A → R
  zero : val 0 = 1
  add : ∀ a b, val (a+b) = val a * val b
  faithful : ∀ a, val a = 1 → a = 0

namespace System
variable (T : System X Γ R) [Law R]
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

theorem phase_relations {K : Nat} {f g : X → R} (same : T.EqualData K f g)
    (s : I → Γ) (ρ : I → A) (e : Encoding A R)
    (support : ∀ i, T.ft f (s i) ≠ 0)
    (ratio : ∀ i, T.ft g (s i) = T.ft f (s i) * e.val (ρ i)) :
    Relations K s ρ := by
  intro w len hz
  have factor (l : List I) :
      prod (fun i => T.ft g (s i)) l =
      prod (fun i => T.ft f (s i)) l * e.val (total ρ l) := by
    induction l with
    | nil => simp only [prod,total,e.zero,Law.one]
    | cons i l ih =>
      rw [prod,prod,ratio,ih,total,e.add]
      ac_rfl
  have cancel_all (l : List I) (a b : R)
      (h : prod (fun i => T.ft f (s i)) l * a = prod (fun i => T.ft f (s i)) l * b) :
      a = b := by
    induction l with
    | nil => simpa only [prod,Law.one] using h
    | cons i l ih =>
      rw [prod,Law.assoc,Law.assoc] at h
      exact ih (Law.cancel (support i) h)
  have h := (factor w).symm.trans (T.zero_sum_products same s w len hz).symm
  exact e.faithful _ (cancel_all w _ 1 (h.trans (right_one _).symm))

end System
end FiveSpots.Fourier

namespace FiveSpots.Fourier
variable {Γ A I : Type} [Ab Γ] [Ab A] {K : Nat} {s : I → Γ} {ρ : I → A}

def Opposites {Γ I : Type} [Ab Γ] (s : I → Γ) :=
  ∀ i, ∃ j, s j = -s i

def MatchesPairs {Γ I A : Type} [Ab Γ] [Ab A] (s : I → Γ) (ρ : I → A) (Φ : Γ → A) :=
  ∀ i j, Φ (s i + s j) = ρ i + ρ j

def PairCover {Γ I : Type} [Ab Γ] (s : I → Γ) :=
  ∀ (i : I) (m : Nat), ∃ u v, s u + s v = dbl (mulN (s i) m)

namespace Relations

theorem inverse_word (h : Relations K s ρ) (two : 2 ≤ K) (neg : Opposites s)
    (w : List I) : ∃ u : List I, u.length = w.length ∧
      total s u = -total s w ∧ total ρ u = -total ρ w := by
  induction w with
  | nil =>
    exact ⟨[],rfl,neg_unique (Ab.zero_add 0),neg_unique (Ab.zero_add 0)⟩
  | cons i w ih =>
    obtain ⟨j,hj⟩ := neg i
    have hj' := neg_unique (x := ρ i) (y := ρ j)
      (by simpa only [total,add_zero] using h [i,j] two (by simp [total,hj]))
    obtain ⟨u,lu,su,ru⟩ := ih
    exact ⟨j::u,by simp [lu],by simp only [total,hj,su,neg_sum],
      by simp only [total,hj',ru,neg_sum]⟩

theorem compare (h : Relations K s ρ) (two : 2 ≤ K) (neg : Opposites s)
    (w v : List I) (len : w.length + v.length ≤ K) (same : total s w = total s v) :
    total ρ w = total ρ v := by
  obtain ⟨u,lu,su,ru⟩ := h.inverse_word two neg v
  have key := h (w++u) (by rwa [List.length_append,lu])
    (by rw [total_append,su,same,add_neg])
  rw [total_append,ru] at key
  exact add_eq_zero key

theorem pairs (h : Relations K s ρ) (four : 4 ≤ K) (neg : Opposites s) :
    ∃ Φ : Γ → A, MatchesPairs s ρ Φ := by
  have pick (z : Γ) : ∃ a : A, ∀ i j, s i + s j = z → a = ρ i + ρ j := by
    by_cases seen : ∃ u v, s u + s v = z
    · obtain ⟨u,v,huv⟩ := seen
      refine ⟨ρ u + ρ v,?_⟩
      intro i j hij
      have q := h.compare (by omega) neg [u,v] [i,j] four
        (by simp only [total,add_zero,huv,hij])
      simpa only [total,add_zero] using q
    · exact ⟨0,fun i j hij => False.elim (seen ⟨i,j,hij⟩)⟩
  exact ⟨fun z => Classical.choose (pick z),
    fun i j => Classical.choose_spec (pick (s i+s j)) i j rfl⟩

theorem local_doubles (h : Relations K s ρ) (six : 6 ≤ K) (neg : Opposites s)
    (cover : PairCover s) :
    ∃ Φ : Γ → A, MatchesPairs s ρ Φ ∧ ∀ (i : I) (m n : Nat),
      Φ (dbl (mulN (s i) m) + dbl (mulN (s i) n)) =
        Φ (dbl (mulN (s i) m)) + Φ (dbl (mulN (s i) n)) := by
  obtain ⟨Φ,matchΦ⟩ := h.pairs (by omega) neg
  refine ⟨Φ,matchΦ,?_⟩
  intro i m n
  obtain ⟨a,b,hab⟩ := cover i m
  obtain ⟨c,d,hcd⟩ := cover i n
  obtain ⟨u,v,huv⟩ := cover i (m+n)
  rw [mulN_add,dbl_add] at huv
  rw [← hab,← hcd] at huv
  rw [← hab,← hcd,← huv,matchΦ,matchΦ,matchΦ]
  have key := h.compare (by omega) neg [u,v] [a,b,c,d] six
    (by simp only [total,add_zero,huv,Ab.assoc])
  simpa only [total,add_zero,Ab.assoc] using key

end Relations
end FiveSpots.Fourier

namespace FiveSpots.Fourier
variable {Γ A I P O : Type} [Ab Γ] [Ab A] [Ab P] [Ab O]

structure Coordinates (D : Data I P O) (s : I → Γ) where
  inc : P → O → Γ
  zero : inc 0 0 = 0
  add : ∀ p q a b, inc (p+q) (a+b) = inc p a + inc q b
  repr : ∀ i, s i = inc (D.p i) (D.o i)

def Closed (D : Data I P O) (N : Nat) : Prop :=
  ∀ i k, Nat.Coprime k N → ∃ j, D.p j = mulN (D.p i) k ∧ D.o j = mulN (D.o i) k

structure Shift (D : Data I P O) (s : I → Γ) (ρ : I → A) where
  δ : Γ → A
  zero : δ 0 = 0
  add : ∀ x y, δ (x+y) = δ x + δ y
  glued : ∀ (i u v : I) (m : Nat), s u + s v = dbl (mulN (s i) m) →
    ρ u + ρ v = δ (s u + s v)
  toBit : A → Bool
  bit_zero : toBit 0 = false
  bit_add : ∀ a b, dbl a = 0 → dbl b = 0 → toBit (a+b) = (toBit a ^^ toBit b)
  read : ∀ i, D.bit i = toBit (ρ i + -(δ (s i)))

variable {D : Data I P O} {s : I → Γ} {ρ : I → A} {K n M : Nat}

theorem Coordinates.word (C : Coordinates D s) (w : List I) :
    total s w = C.inc (total D.p w) (total D.o w) := by
  induction w with
  | nil => exact C.zero.symm
  | cons i w ih => rw [total,total,total,C.add,ih,C.repr i]

theorem Coordinates.scale (C : Coordinates D s) (i : I) (k : Nat) :
    C.inc (mulN (D.p i) k) (mulN (D.o i) k) = mulN (s i) k := by
  induction k with
  | zero => exact C.zero
  | succ k ih => rw [mulN,mulN,mulN,C.add,ih,← C.repr]

theorem odd_unit {k : Nat} (h : Nat.Coprime k (2^(n+1)*M)) : k%2 = 1 := by
  apply Classical.byContradiction
  intro even
  have a : 2 ∣ k := by omega
  have b : 2 ∣ 2^(n+1)*M := by
    exact ⟨2^n*M,by rw [Nat.pow_succ]; ac_rfl⟩
  have bad := Nat.dvd_gcd a b
  unfold Nat.Coprime at h
  rw [h] at bad
  omega

namespace Shift
variable (B : Shift D s ρ)

def residual (i : I) := ρ i + -(B.δ (s i))

omit [Ab P] [Ab O] in
theorem pair (i u v : I) (m : Nat) (h : s u+s v = dbl (mulN (s i) m)) :
    B.residual u + B.residual v = 0 := by
  calc
    _ = (ρ u + ρ v) + -(B.δ (s u) + B.δ (s v)) := by
      unfold residual; rw [neg_sum];ac_rfl
    _ = 0 := by rw [B.glued i u v m h,← B.add,add_neg]

omit [Ab P] [Ab O] in
theorem is_sign (i : I) : dbl (B.residual i) = 0 :=
  B.pair i i i 1 (by simp [mulN,dbl])

omit [Ab P] [Ab O] in
theorem bits (w : List I) :
    dbl (total B.residual w) = 0 ∧ parity D.bit w = B.toBit (total B.residual w) := by
  induction w with
  | nil => exact ⟨dbl_zero,B.bit_zero.symm⟩
  | cons i w ih =>
    rw [total,parity,dbl_add,B.is_sign,ih.1,Ab.zero_add,B.bit_add _ _ (B.is_sign i) ih.1,
        ih.2,B.read]
    exact ⟨rfl,rfl⟩

include B

theorem tests (C : Coordinates D s) (rel : Relations K s ρ) :
    D.Tests K := by
  intro w len hp ho
  have eq : total s w = 0 := by rw [C.word,hp,ho,C.zero]
  have diff (l : List I) : total B.residual l = total ρ l + -(B.δ (total s l)) := by
    induction l with
    | nil => simp only [total,B.zero,add_neg]
    | cons i l ih =>
      rw [total,ih,total,total,B.add,neg_sum]
      unfold residual;ac_rfl
  rw [(B.bits w).2,diff,eq,B.zero,rel w len eq,add_neg,B.bit_zero]

theorem orbit (C : Coordinates D s) (neg : Opposites s)
    (closed : Closed D (2^(n+1)*M)) : D.UnitOrbit (2^(n+1)*M) := by
  intro i k hk
  obtain ⟨j,pj,oj⟩ := closed i k hk
  obtain ⟨v,hv⟩ := neg i
  have even : s j + s v = dbl (mulN (s i) (k/2)) := by
    have sj : s j = mulN (s i) k := by rw [C.repr j,pj,oj,C.scale]
    have odd := odd_unit hk
    have eq := modified (s i) (k/2)
    rw [show 1 + 2*(k/2) = k by omega] at eq
    rw [sj,hv,eq,Ab.comm (s i),Ab.assoc,add_neg,add_zero]
  have h1 := B.pair i j v (k/2) even
  have h2 := B.pair i i v 0 (by simp [hv,mulN])
  have same : B.residual j = B.residual i :=
    (neg_unique ((Ab.comm _ _).trans h1)).trans
      (neg_unique ((Ab.comm _ _).trans h2)).symm
  refine ⟨j,pj,oj,?_⟩
  rw [B.read,B.read]
  exact congrArg B.toBit same
end Shift

theorem System.recover_after_shift {Z X Y R : Type} [Ab Z] [Ab X] [Coeff R]
    [OfNat R 1] [Law R] (T : System Z Γ R) {r : Nat} {f g : Z → R}
    (same : T.EqualData (2*r+2) f g)
    (e : Encoding A R) (support : ∀ i, T.ft f (s i) ≠ 0)
    (ratio : ∀ i, T.ft g (s i) = T.ft f (s i) * e.val (ρ i))
    (C : Coordinates D s) (neg : Opposites s)
    (closed : Closed D (2^(n+1)*M)) (B : Shift D s ρ)
    {gs : List P} (size : gs.length ≤ r) (basis : ∀ x, Combo gs x)
    (odd : M % 2 = 1) (kp : ∀ x : P, powTwo (n+1) x = 0)
    (ko : ∀ y : O, mulN y M = 0) (gen : Generates D.p)
    (U : Table X O R) (kx : ∀ x : X, mulN x M = 0)
    (rows : O → List I) (key : ∀ a i, i ∈ rows a → D.o i = a)
    (weight : Y → I → R)
    (xs : Y → List X) (ys : (P → Bool) → Y → List X)
    (nx : ∀ y, (xs y).Nodup) (ny : ∀ χ, IsSign χ → ∀ y, (ys χ y).Nodup)
    (hx : ∀ y a, U.spectrum (xs y) a = total (weight y) (rows a))
    (hy : ∀ χ, IsSign χ → ∀ y a, U.spectrum (ys χ y) a =
        total (fun i => flip (D.bit i ^^ χ (D.p i)) (weight y i)) (rows a)) :
    ∃ χ : P → Bool, IsSign χ ∧ ∀ y x, x ∈ xs y ↔ x ∈ ys χ y := by
  have rel := T.phase_relations same s ρ e support ratio
  have test := B.tests C rel
  have unit := B.orbit C neg closed
  exact D.recover_slices size basis odd kp ko gen unit test U kx rows key weight xs ys nx ny hx hy

end FiveSpots.Fourier

namespace FiveSpots.Fourier.Gluing
variable {Γ A I : Type} [Ab Γ] [Ab A]
variable {s : I → Γ} {ρ : I → A} {r : Nat}

def piece {B : Type} [Ab B] (f : I → B) (k : Nat) (i : I) := mulN (dbl (f i)) k

structure Blocks (s : I → Γ) (r : Nat) where
  keys : List Nat
  rebuild : ∀ i, total (fun k => piece s k i) keys = dbl (s i)
  small : ∀ k, k ∈ keys → ∃ js : List I, js.length ≤ r ∧
    ∀ i, Combo (js.map (piece s k)) (piece s k i)

def LocalRule (s : I → Γ) (ρ : I → A) (Φ : Γ → A) : Prop :=
  MatchesPairs s ρ Φ ∧ ∀ (i : I) (m n : Nat),
    Φ (dbl (mulN (s i) m) + dbl (mulN (s i) n)) =
      Φ (dbl (mulN (s i) m)) + Φ (dbl (mulN (s i) n))

variable {Φ : Γ → A}

theorem twice_mul (x : Γ) (m : Nat) : dbl (mulN x m) = mulN (dbl x) m :=
  (mulN_sum x x m).symm

theorem LocalRule.eval (h : LocalRule s ρ Φ) (i : I) (m : Nat) :
    Φ (piece s m i) = piece ρ m i := by
  have add (a b : Nat) : Φ (piece s (a+b) i) = Φ (piece s a i) + Φ (piece s b i) := by
    unfold piece
    rw [mulN_add]
    simpa only [twice_mul] using h.2 i a b
  have one : Φ (piece s 1 i) = dbl (ρ i) := by
    simpa only [piece,mulN,Ab.zero_add,dbl] using h.1 i i
  induction m with
  | zero =>
    have t := add 0 0
    have hh := congrArg (fun x => -Φ (piece s 0 i) + x) t
    change -Φ (piece s 0 i) + Φ (piece s 0 i) =
      -Φ (piece s 0 i) + (Φ (piece s 0 i) + Φ (piece s 0 i)) at hh
    rw [← Ab.assoc,Ab.neg_add,Ab.zero_add] at hh
    exact hh.symm
  | succ m ih => rw [add,ih,one];rfl

theorem LocalRule.pack (h : LocalRule s ρ Φ) (cover : PairCover s) (k : Nat)
    (i : I) (n : Nat) : ∃ w : List I, w.length = 2 ∧
    total s w = mulN (piece s k i) n ∧ total ρ w = mulN (piece ρ k i) n := by
  obtain ⟨a,b,hp⟩ := cover i (k*n)
  rw [twice_mul] at hp
  have ha : ρ a + ρ b = piece ρ (k*n) i :=
    (h.1 a b).symm.trans ((congrArg Φ hp).trans (h.eval i (k*n)))
  refine ⟨[a,b],rfl,?_,?_⟩
  · simpa only [piece,total,add_zero,mulN_mul] using hp
  · simpa only [piece,total,add_zero,mulN_mul] using ha

def Joint (p : I → Γ) (q : I → A) : List I → Γ → A → Prop
  | [], x, y => x = 0 ∧ y = 0
  | i::js, x, y => ∃ (n : Nat) (a : Γ) (b : A), Joint p q js a b ∧
        x = mulN (p i) n + a ∧ y = mulN (q i) n + b

variable {p : I → Γ} {q : I → A} {js : List I} {x u : Γ} {y v : A}

theorem Joint.zero (p : I → Γ) (q : I → A) (l : List I) : Joint p q l 0 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => exact ⟨0,0,0,ih,(Ab.zero_add _).symm,(Ab.zero_add _).symm⟩

theorem lift_combo (q : I → A) (h : Combo (js.map p) x) : ∃ y, Joint p q js x y := by
  induction js generalizing x with
  | nil => exact ⟨0,h,rfl⟩
  | cons i js ih =>
    obtain ⟨n,a,ha,rfl⟩ := h
    obtain ⟨b,hb⟩ := ih ha
    exact ⟨_,n,a,b,hb,rfl,rfl⟩

theorem Joint.add (h : Joint p q js x y) (g : Joint p q js u v) :
    Joint p q js (x+u) (y+v) := by
  induction js generalizing x y u v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := g
    exact ⟨add_zero _,add_zero _⟩
  | cons i js ih =>
    obtain ⟨n,a,b,hab,rfl,rfl⟩ := h
    obtain ⟨m,c,d,hcd,rfl,rfl⟩ := g
    exact ⟨n+m,a+c,b+d,ih hab hcd,by rw [mulN_add];ac_rfl,by rw [mulN_add];ac_rfl⟩

theorem Joint.word {k : Nat} (h : Joint (piece s k) (piece ρ k) js x y)
    (loc : LocalRule s ρ Φ) (cover : PairCover s) :
    ∃ w : List I, w.length = 2*js.length ∧ total s w = x ∧ total ρ w = y := by
  induction js generalizing x y with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],rfl,rfl,rfl⟩
  | cons i js ih =>
    obtain ⟨n,a,b,hab,rfl,rfl⟩ := h
    obtain ⟨w,hw,hx,hy⟩ := ih hab
    obtain ⟨v,hv,hp,hq⟩ := loc.pack cover k i n
    refine ⟨v++w,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons];omega
    · rw [total_append,hp,hx]
    · rw [total_append,hq,hy]

theorem block_sound (rel : Relations (2*r+2) s ρ) (neg : Opposites s)
    (loc : LocalRule s ρ Φ) (cover : PairCover s) {k : Nat}
    (size : js.length ≤ r) (span : ∀ i, Combo (js.map (piece s k)) (piece s k i))
    (w : List I) (hz : total (piece s k) w = 0) : total (piece ρ k) w = 0 := by
  have each (i : I) : Joint (piece s k) (piece ρ k) js (piece s k i) (piece ρ k i) := by
    obtain ⟨b,hb⟩ := lift_combo (piece ρ k) (span i)
    obtain ⟨u,hu,hx,hy⟩ := hb.word loc cover
    obtain ⟨v,hv,hp,hq⟩ := loc.pack cover k i 1
    simp only [mulN,Ab.zero_add] at hp hq
    have eq := rel.compare (by omega) neg u v (by omega) (hx.trans hp.symm)
    rw [hy,hq] at eq
    exact eq ▸ hb
  have collect (l : List I) :
      Joint (piece s k) (piece ρ k) js (total (piece s k) l) (total (piece ρ k) l) := by
    induction l with
    | nil => exact Joint.zero _ _ _
    | cons i l ih => exact (each i).add ih
  obtain ⟨v,hv,hp,hq⟩ := (collect w).word loc cover
  exact hq.symm.trans (rel v (by omega) (hp.trans hz))

theorem phase_rebuild (B : Blocks s r) (loc : LocalRule s ρ Φ) (i : I) :
    total (fun k => piece ρ k i) B.keys = dbl (ρ i) := by
  have multiples (ks : List Nat) : ∃ m,
      total (fun k => piece s k i) ks = piece s m i ∧
      total (fun k => piece ρ k i) ks = piece ρ m i := by
    induction ks with
    | nil => exact ⟨0,rfl,rfl⟩
    | cons k ks ih =>
      obtain ⟨m,hx,hy⟩ := ih
      exact ⟨k+m,by rw [total,hx];unfold piece;rw [mulN_add],
        by rw [total,hy];unfold piece;rw [mulN_add]⟩
  obtain ⟨m,hx,hy⟩ := multiples B.keys
  rw [hy,← loc.eval,← hx,B.rebuild]
  exact loc.1 i i

theorem piece_total (s : I → Γ) (k : Nat) (w : List I) :
    total (piece s k) w = mulN (total (fun i => dbl (s i)) w) k := by
  induction w with
  | nil => exact (mulN_zero _).symm
  | cons i w ih => rw [total,total,mulN_sum,ih];rfl

theorem swap (f : Nat → I → A) (ks : List Nat) (w : List I) :
    total (fun i => total (fun k => f k i) ks) w =
    total (fun k => total (f k) w) ks := by
  induction ks with
  | nil => simp only [total,total_zero]
  | cons k ks ih => simp only [total,total_add,ih]

theorem doubled_sound (rel : Relations (2*r+2) s ρ) (neg : Opposites s)
    (loc : LocalRule s ρ Φ) (cover : PairCover s) (B : Blocks s r)
    (w : List I) (hz : total (fun i => dbl (s i)) w = 0) :
    total (fun i => dbl (ρ i)) w = 0 := by
  have part (k : Nat) (hk : k ∈ B.keys) : total (piece ρ k) w = 0 := by
    obtain ⟨l,sz,gen⟩ := B.small k hk
    exact block_sound rel neg loc cover sz gen w (by rw [piece_total,hz,mulN_zero])
  have collect (ks : List Nat) (sub : ∀ k, k ∈ ks → k ∈ B.keys) :
      total (fun k => total (piece ρ k) w) ks = 0 := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [total,part k (sub k (by simp)),Ab.zero_add]
      exact ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
  have point : (fun i => dbl (ρ i)) = (fun i => total (fun k => piece ρ k i) B.keys) :=
    funext (fun i => (phase_rebuild B loc i).symm)
  rw [point,swap (piece ρ)]
  exact collect _ (fun _ h => h)

end FiveSpots.Fourier.Gluing

namespace FiveSpots.Fourier.Gluing
variable {Γ A I : Type} [Ab Γ] [Ab A] {N : Nat} {R : Γ → A → Prop}

def Roots (A : Type) [Ab A] := ∀ (m : Nat), 0 < m → ∀ a : A, ∃ b, mulN b m = a

structure Partial (R : Γ → A → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x u y v}, R x y → R u v → R (x+u) (y+v)
  kernel : ∀ {a}, R 0 a → a = 0

theorem least_hit {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,q⟩ := earlier
      exact ih k hk q
    · exact ⟨n,h,fun k q => Nat.le_of_not_lt (fun lt => earlier ⟨k,lt,q⟩)⟩

namespace Partial
theorem multiple (h : Partial R) {x : Γ} {y : A} (a : R x y) (n : Nat) :
    R (mulN x n) (mulN y n) := by
  induction n with
  | zero => exact h.zero
  | succ n ih => exact h.add ih a

theorem opposite (h : Partial R) (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0)
    {x : Γ} {y : A} (a : R x y) : ∃ v, R (-x) v := by
  have k := h.multiple a (N-1)
  rw [negative_action pos (kill x)] at k
  exact ⟨_,k⟩

theorem unique (h : Partial R) (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0)
    {x : Γ} {y z : A} (a : R x y) (b : R x z) : y = z := by
  obtain ⟨v,hv⟩ := h.opposite pos kill a
  have one := h.add hv a
  have two := h.add hv b
  rw [Ab.neg_add] at one two
  exact (neg_unique (h.kernel one)).trans (neg_unique (h.kernel two)).symm

theorem choose_root (h : Partial R) (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0)
    (roots : Roots A) (t : Γ) :
    ∃ b : A, ∀ (n : Nat) (x : Γ) (y : A), R x y →
      x + mulN t n = 0 → y + mulN b n = 0 := by
  let hit (m : Nat) := 0 < m ∧ ∃ a, R (mulN t m) a
  have endpt : hit N := ⟨pos,0,by rw [kill];exact h.zero⟩
  obtain ⟨m,⟨mp,a,ha⟩,least⟩ := least_hit N endpt
  obtain ⟨b,hb⟩ := roots m mp a
  refine ⟨b,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y hxy eq
    by_cases z : n = 0
    · subst n
      rw [mulN,add_zero] at eq ⊢
      subst x
      exact h.kernel hxy
    obtain ⟨v,hv⟩ := h.opposite pos kill hxy
    rw [← neg_unique eq] at hv
    have le := least n ⟨by omega,v,hv⟩
    have decomp := Nat.add_sub_of_le le
    have step : (x + mulN t m) + mulN t (n-m) = 0 := by
      rw [Ab.assoc,← mulN_add,decomp,eq]
    have result := ih (n-m) (by omega) _ _ (h.add hxy ha) step
    rw [← hb,Ab.assoc,← mulN_add,decomp] at result
    exact result

theorem adjoin (h : Partial R) (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0)
    (roots : Roots A) (t : Γ) :
    ∃ S : Γ → A → Prop, Partial S ∧ (∀ x y, R x y → S x y) ∧ ∃ b, S t b := by
  obtain ⟨b,good⟩ := h.choose_root pos kill roots t
  let S (u : Γ) (v : A) := ∃ (n : Nat) (x : Γ) (y : A),
    R x y ∧ x + mulN t n = u ∧ y + mulN b n = v
  have keep (x y) (hxy : R x y) : S x y :=
    ⟨0,x,y,hxy,add_zero _,add_zero _⟩
  refine ⟨S,⟨keep 0 0 h.zero,?_,?_⟩,keep,b,1,0,0,h.zero,by simp [mulN],by simp [mulN]⟩
  · rintro _ _ _ _ ⟨n,x,y,hxy,rfl,rfl⟩ ⟨m,u,v,huv,rfl,rfl⟩
    exact ⟨n+m,x+u,y+v,h.add hxy huv,by rw [mulN_add];ac_rfl,by rw [mulN_add];ac_rfl⟩
  · rintro _ ⟨n,x,y,hxy,eq,rfl⟩
    exact good n x y hxy eq

theorem enlarge (h : Partial R) (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0)
    (roots : Roots A) (gs : List Γ) :
    ∃ S : Γ → A → Prop, Partial S ∧ (∀ x y, R x y → S x y) ∧
      ∀ x, Combo gs x → ∃ y, S x y := by
  induction gs with
  | nil =>
    refine ⟨R,h,fun _ _ a => a,?_⟩
    intro x hx
    have he : x = 0 := hx
    exact ⟨0,he.symm ▸ h.zero⟩
  | cons t gs ih =>
    obtain ⟨S,ok,keep,span⟩ := ih
    obtain ⟨U,ok',keep',b,hb⟩ := ok.adjoin pos kill roots t
    refine ⟨U,ok',fun x y a => keep' x y (keep x y a),?_⟩
    rintro _ ⟨n,x,hx,rfl⟩
    obtain ⟨v,hv⟩ := span x hx
    exact ⟨_,ok'.add (ok'.multiple hb n) (keep' _ _ hv)⟩

theorem extend (h : Partial R) (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0)
    (roots : Roots A) {gs : List Γ} (span : ∀ x, Combo gs x) :
    ∃ δ : Γ → A, δ 0 = 0 ∧ (∀ x y, δ (x+y) = δ x + δ y) ∧
      ∀ x y, R x y → δ x = y := by
  obtain ⟨S,ok,keep,all⟩ := h.enlarge pos kill roots gs
  let δ (x : Γ) := Classical.choose (all x (span x))
  have graph (x : Γ) : S x (δ x) := Classical.choose_spec (all x (span x))
  exact ⟨δ,ok.kernel (graph 0),
    fun x y => ok.unique pos kill (graph _) (ok.add (graph x) (graph y)),
    fun x y a => ok.unique pos kill (graph _) (keep x y a)⟩
end Partial
end FiveSpots.Fourier.Gluing

namespace FiveSpots.Fourier.Gluing
variable {Γ A I : Type} [Ab Γ] [Ab A] {s : I → Γ} {ρ : I → A}
variable {r N : Nat} {gs : List Γ}

def Global (s : I → Γ) (ρ : I → A) (δ : Γ → A) : Prop :=
  δ 0 = 0 ∧ (∀ x y, δ (x+y) = δ x + δ y) ∧
    ∀ (i u v : I) (m : Nat), s u + s v = dbl (mulN (s i) m) →
      ρ u + ρ v = δ (s u + s v)

def Graph (s : I → Γ) (ρ : I → A) (x : Γ) (a : A) : Prop :=
  ∃ w : List I, total (fun i => dbl (s i)) w = x ∧ total (fun i => dbl (ρ i)) w = a

theorem global_of_local {Φ : Γ → A} (rel : Relations (2*r+2) s ρ) (neg : Opposites s)
    (loc : LocalRule s ρ Φ) (cover : PairCover s) (blocks : Blocks s r)
    (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0) (span : ∀ x, Combo gs x)
    (roots : Roots A) : ∃ δ : Γ → A, Global s ρ δ := by
  have ok : Partial (Graph s ρ) := by
    refine ⟨⟨[],rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨w,rfl,rfl⟩ ⟨v,rfl,rfl⟩
      exact ⟨w++v,total_append _ _ _,total_append _ _ _⟩
    · rintro _ ⟨w,hz,rfl⟩
      exact doubled_sound rel neg loc cover blocks w hz
  obtain ⟨δ,zero,add,agree⟩ := ok.extend pos kill roots span
  refine ⟨δ,zero,add,?_⟩
  intro i u v m h
  have twice : Graph s ρ (dbl (s i)) (dbl (ρ i)) :=
    ⟨[i],by simp [total],by simp [total]⟩
  have act := agree _ _ (ok.multiple twice m)
  rw [twice_mul] at h
  rw [← loc.1 u v,h,act]
  exact loc.eval i m

theorem global_character (rank : 2 ≤ r) (rel : Relations (2*r+2) s ρ)
    (neg : Opposites s) (cover : PairCover s) (blocks : Blocks s r)
    (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0) (span : ∀ x, Combo gs x)
    (roots : Roots A) : ∃ δ : Γ → A, Global s ρ δ := by
  obtain ⟨Φ,h₁,h₂⟩ := rel.local_doubles (by omega) neg cover
  exact global_of_local (Φ := Φ) rel neg ⟨h₁,h₂⟩ cover blocks pos kill span roots

def UniqueMinus (A : Type) [Ab A] : Prop :=
  ∀ a b : A, dbl a = 0 → dbl b = 0 → a ≠ 0 → b ≠ 0 → a = b

noncomputable def signBit (a : A) : Bool := by
  classical
  exact if a = 0 then false else true

theorem signBit_zero : signBit (0 : A) = false := by simp [signBit]

theorem signBit_add (one : UniqueMinus A) (a b : A)
    (ha : dbl a = 0) (hb : dbl b = 0) :
    signBit (a+b) = (signBit a ^^ signBit b) := by
  by_cases x : a = 0
  · simp [x,signBit_zero]
  by_cases y : b = 0
  · simp [y,signBit_zero]
  have he := one a b ha hb x y
  have hh : a+b = 0 := by rw [← he];exact ha
  rw [hh,signBit_zero,he,Bool.xor_self]

variable {P O : Type} [Ab P] [Ab O]

noncomputable def signed (D : Data I P O) (s : I → Γ) (ρ : I → A) (δ : Γ → A) :
    Data I P O := {D with bit := fun i => signBit (ρ i + -(δ (s i)))}

noncomputable def Global.shift {δ : Γ → A} (g : Global s ρ δ) (one : UniqueMinus A) (D : Data I P O) :
    Shift (signed D s ρ δ) s ρ where
  δ := δ
  zero := g.1
  add := g.2.1
  glued := g.2.2
  toBit := signBit
  bit_zero := signBit_zero
  bit_add := signBit_add one
  read _ := rfl

variable {Z R : Type} [Ab Z] [Coeff R] [OfNat R 1] [Law R]
variable {D : Data I P O} {n M : Nat} {ps : List P}

theorem from_counts (T : System Z Γ R) {f g : Z → R}
    (rank : 2 ≤ r) (same : T.EqualData (2*r+2) f g)
    (e : Encoding A R) (support : ∀ i, T.ft f (s i) ≠ 0)
    (ratio : ∀ i, T.ft g (s i) = T.ft f (s i) * e.val (ρ i))
    (neg : Opposites s) (cover : PairCover s) (blocks : Blocks s r)
    (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0) (span : ∀ x, Combo gs x)
    (roots : Roots A) (one : UniqueMinus A)
    (C : Coordinates D s) (closed : Closed D (2^(n+1)*M))
    (size : ps.length ≤ r) (basis : ∀ x, Combo ps x)
    (odd : M % 2 = 1) (kp : ∀ x : P, powTwo (n+1) x = 0)
    (ko : ∀ y : O, mulN y M = 0) (gen : Generates D.p) :
    ∃ δ : Γ → A, Global s ρ δ ∧ ∃ χ : P → Bool, IsSign χ ∧ (signed D s ρ δ).Aligned χ := by
  have rel := T.phase_relations same s ρ e support ratio
  obtain ⟨δ,gδ⟩ := global_character rank rel neg cover blocks pos kill span roots
  let B := gδ.shift one D
  have C' : Coordinates (signed D s ρ δ) s := ⟨C.inc,C.zero,C.add,C.repr⟩
  have cl : Closed (signed D s ρ δ) (2^(n+1)*M) := closed
  exact ⟨δ,gδ,(signed D s ρ δ).parity_from_units size basis odd kp ko gen
    (B.orbit C' neg cl) (B.tests C' rel)⟩

end FiveSpots.Fourier.Gluing

namespace FiveSpots.Fourier.Gluing

theorem strip (m N : Nat) (pos : 0 < N) :
    ∃ c, c ∣ N ∧ Nat.Coprime m c ∧
      ∀ u, Nat.Coprime u m → Nat.Coprime u c → Nat.Coprime u N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : Nat.Coprime m N
    · exact ⟨N,Nat.dvd_refl _,h,fun _ _ hu => hu⟩
    let d := Nat.gcd m N
    have hd : 0 < d := Nat.gcd_pos_of_pos_right m pos
    have hn : d ≠ 1 := h
    have dn : d ∣ N := Nat.gcd_dvd_right m N
    have dm : d ∣ m := Nat.gcd_dvd_left m N
    have eq := Nat.mul_div_cancel' dn
    obtain ⟨c,cd,hmc,step⟩ := ih (N/d) (Nat.div_lt_self pos (by omega))
      (Nat.div_pos (Nat.le_of_dvd pos dn) hd)
    have dvd : N/d ∣ N := ⟨d,by rw [Nat.mul_comm,eq]⟩
    refine ⟨c,Nat.dvd_trans cd dvd,hmc,?_⟩
    intro u um uc
    have hu := (Nat.Coprime.coprime_dvd_right dm um).mul_right (step u um uc)
    rwa [eq] at hu

theorem unit_difference {N : Nat} (pos : 0 < N) (m : Nat) :
    ∃ a b : Nat, Nat.Coprime a N ∧ Nat.Coprime b N ∧ a + N*m = 2*m + b := by
  obtain ⟨c,dvd,mc,good⟩ := strip m N pos
  have minus : Nat.Coprime (N-1) c :=
    Nat.Coprime.coprime_dvd_right dvd (negative_unit pos)
  refine ⟨m+c,c+(N-1)*m,good _ ?_ ?_,good _ ?_ ?_,?_⟩
  · unfold Nat.Coprime
    rw [Nat.gcd_self_add_left];exact mc.symm
  · unfold Nat.Coprime
    rw [Nat.gcd_add_self_left];exact mc
  · unfold Nat.Coprime
    rw [Nat.gcd_add_mul_right_left];exact mc.symm
  · unfold Nat.Coprime
    rw [Nat.gcd_self_add_left];exact minus.mul_left mc
  · have h : (N-1)*m + m = N*m := by
      rw [← Nat.succ_mul,show (N-1).succ = N by omega]
    omega

variable {Γ P O I : Type} [Ab Γ] [Ab P] [Ab O]
variable {D : Data I P O} {s : I → Γ} {n M : Nat}

theorem closed_pairs (C : Coordinates D s) (cl : Closed D (2^n*M))
    (posM : 0 < M) (kp : ∀ x : P, powTwo n x = 0) (ko : ∀ y : O, mulN y M = 0) :
    Opposites s ∧ PairCover s := by
  have pos : 0 < 2^n*M := Nat.mul_pos (Nat.pow_pos (by decide)) posM
  have kill (i : I) : mulN (s i) (2^n*M) = 0 := by
    have hp : mulN (D.p i) (2^n*M) = 0 := by
      rw [mulN_mul,mulN_two_pow,kp,mulN_zero]
    have ho : mulN (D.o i) (2^n*M) = 0 := by
      rw [Nat.mul_comm,mulN_mul,ko,mulN_zero]
    rw [← C.scale,hp,ho,C.zero]
  have action (i : I) (k : Nat) (hk : Nat.Coprime k (2^n*M)) :
      ∃ j, s j = mulN (s i) k := by
    obtain ⟨j,pj,oj⟩ := cl i k hk
    exact ⟨j,by rw [C.repr j,pj,oj,C.scale]⟩
  have neg : Opposites s := by
    intro i
    obtain ⟨j,hj⟩ := action i _ (negative_unit pos)
    exact ⟨j,hj.trans (negative_action pos (kill i))⟩
  refine ⟨neg,?_⟩
  intro i m
  obtain ⟨a,b,ha,hb,eq⟩ := unit_difference pos m
  obtain ⟨u,hu⟩ := action i a ha
  obtain ⟨v,hv⟩ := action i b hb
  obtain ⟨z,hz⟩ := neg v
  have h := congrArg (mulN (s i)) eq
  rw [mulN_add,mulN_mul _ (2^n*M),kill,mulN_zero,add_zero,mulN_add,
    Nat.two_mul,mulN_add] at h
  exact ⟨u,z,by rw [hu,hz,hv,h,Ab.assoc,add_neg,add_zero];rfl⟩

end FiveSpots.Fourier.Gluing

namespace FiveSpots.Fourier.Gluing
variable {Γ A I P O Z X R : Type} [Ab Γ] [Ab A] [Ab P] [Ab O] [Ab X] [Coeff R]

def SliceConclusion (D : Data I P O) (χ : P → Bool) (U : Table X O R) : Prop :=
  ∀ (rows : O → List I), (∀ a i, i ∈ rows a → D.o i = a) →
  ∀ (weight : I → R) (xs ys : List X), xs.Nodup → ys.Nodup →
  (∀ a, U.spectrum xs a = total weight (rows a)) →
  (∀ a, U.spectrum ys a =
    total (fun i => flip (D.bit i ^^ χ (D.p i)) (weight i)) (rows a)) →
  ∀ x, x ∈ xs ↔ x ∈ ys

variable {D : Data I P O} {χ : P → Bool} {M n r N : Nat}

omit [Ab P] [Ab O] in
theorem slices (al : D.Aligned χ) (U : Table X O R) (odd : M % 2 = 1)
    (kx : ∀ x : X, mulN x M = 0) : SliceConclusion D χ U := by
  intro rows key weight xs ys nx ny hx hy
  refine U.signs_determine odd kx nx ny ?_
  intro a
  obtain ⟨b,hb⟩ := D.aligned_slice al a
  rw [hy a,hx a,fold_flip (rows a) (fun i => D.bit i ^^ χ (D.p i)) weight b
      (fun i hi => hb i (key a i hi))]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [Ab Z] [OfNat R 1] [Law R] {s : I → Γ} {ρ : I → A}
variable {gs : List Γ} {ps : List P}

theorem recover (T : System Z Γ R) {f g : Z → R}
    (rank : 2 ≤ r) (same : T.EqualData (2*r+2) f g)
    (e : Encoding A R) (support : ∀ i, T.ft f (s i) ≠ 0)
    (ratio : ∀ i, T.ft g (s i) = T.ft f (s i) * e.val (ρ i))
    (blocks : Blocks s r)
    (pos : 0 < N) (kill : ∀ x : Γ, mulN x N = 0) (span : ∀ x, Combo gs x)
    (roots : Roots A) (one : UniqueMinus A)
    (C : Coordinates D s) (closed : Closed D (2^(n+1)*M))
    (size : ps.length ≤ r) (basis : ∀ x, Combo ps x)
    (odd : M % 2 = 1) (kp : ∀ x : P, powTwo (n+1) x = 0)
    (ko : ∀ y : O, mulN y M = 0) (gen : Generates D.p)
    (U : Table X O R) (kx : ∀ x : X, mulN x M = 0) :
    ∃ δ : Γ → A, Global s ρ δ ∧ ∃ χ : P → Bool, IsSign χ ∧
      (signed D s ρ δ).Aligned χ ∧ SliceConclusion (signed D s ρ δ) χ U := by
  obtain ⟨neg,cover⟩ := closed_pairs C closed (by omega) kp ko
  obtain ⟨δ,gδ,χ,gχ,al⟩ := from_counts T rank same e support ratio neg cover blocks
    pos kill span roots one C closed size basis odd kp ko gen
  exact ⟨δ,gδ,χ,gχ,al,slices al U odd kx⟩

end FiveSpots.Fourier.Gluing

namespace FiveSpots.Fourier.Gluing.Decomp

def IsPrime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem inverse {a b : Nat} (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b) :
    ∃ u v : Nat, a*u = 1+b*v := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases single : b = 1
    · subst b
      exact ⟨1,a-1,by rw [Nat.mul_one,Nat.one_mul];omega⟩
    have next : Nat.Coprime b (a%b) := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm,← Nat.gcd_rec]
      exact co.symm
    have rem : 0 < a%b := by
      have h := next.symm.gcd_eq_one
      by_cases hz : a%b = 0
      · rw [hz,Nat.gcd_zero_left] at h
        exact False.elim (single h)
      · omega
    obtain ⟨u,v,h⟩ := ih (a%b) (Nat.mod_lt a hb) hb rem next
    let q := u + (a/b)*v
    have reverse : a*v + 1 = b*q := by
      calc
        a*v + 1 = (a%b + b*(a/b))*v + 1 := by rw [Nat.mod_add_div]
        _ = b*q := by
          unfold q
          rw [Nat.add_mul,Nat.mul_add b u,h,Nat.mul_assoc b (a/b) v]
          omega
    have e := congrArg (fun z => z * (b-1)) reverse
    change (a*v + 1)*(b-1) = b*q*(b-1) at e
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc a,Nat.mul_assoc b] at e
    have pos : 0 < q*(b-1) := by
      by_cases hz : q*(b-1) = 0
      · rw [hz,Nat.mul_zero] at e
        omega
      · omega
    obtain ⟨t,ht⟩ : ∃ t, q*(b-1) = t+1 := ⟨q*(b-1)-1,by omega⟩
    rw [ht,Nat.mul_succ] at e
    exact ⟨v*(b-1),t,by omega⟩

theorem extract {p N : Nat} (hp : 1 < p) (pos : 0 < N) :
    ∃ a m : Nat, 0 < m ∧ m ≤ N ∧ N = p^a*m ∧ ¬p ∣ m := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases divides : p ∣ N
    · have lower := Nat.div_pos (Nat.le_of_dvd pos divides) (by omega)
      have upper := Nat.div_lt_self pos hp
      obtain ⟨a,m,hpos,hmax,eq,free⟩ := ih (N/p) upper lower
      refine ⟨a+1,m,hpos,by omega,?_,free⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← eq,Nat.mul_div_cancel' divides]
    · exact ⟨0,N,pos,Nat.le_refl _,by simp,divides⟩

theorem prime_factor {N : Nat} (h : 1 < N) : ∃ p : Nat, IsPrime p ∧ p ∣ N := by
  obtain ⟨p,⟨hp,dvd⟩,least⟩ := least_hit (P := fun d => 1 < d ∧ d ∣ N) N
    ⟨h,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,?_⟩,dvd⟩
  intro d hd
  by_cases one : d = 1
  · exact Or.inl one
  have positive := Nat.pos_of_dvd_of_pos hd (by omega)
  have upper := Nat.le_of_dvd (by omega) hd
  have lower := least d ⟨by omega,Nat.dvd_trans hd dvd⟩
  exact Or.inr (Nat.le_antisymm upper lower)

theorem IsPrime.coprime {p m : Nat} (hp : IsPrime p) (free : ¬p ∣ m) :
    Nat.Coprime p m := by
  rcases hp.2 _ (Nat.gcd_dvd_left p m) with unit | all
  · exact unit
  · have g := Nat.gcd_dvd_right p m
    rw [all] at g
    exact False.elim (free g)

theorem factor {N : Nat} (h : 1 < N) :
    ∃ p a m : Nat, IsPrime p ∧ 0 < a ∧ 0 < m ∧ m < N ∧
      N = p^a*m ∧ Nat.Coprime (p^a) m := by
  obtain ⟨p,hp,dvd⟩ := prime_factor h
  obtain ⟨a,m,mp,mle,eq,free⟩ := extract hp.1 (show 0 < N by omega)
  have mn : m ≠ N := by
    intro same
    exact free (same.symm ▸ dvd)
  have ap : 0 < a := by
    by_cases z : a = 0
    · rw [z,Nat.pow_zero,Nat.one_mul] at eq
      exact False.elim (mn eq.symm)
    · omega
  exact ⟨p,a,m,hp,ap,mp,by omega,eq,(hp.coprime free).pow_left _⟩

theorem split_even {N : Nat} (pos : 0 < N) :
    ∃ n M : Nat, N = 2^n*M ∧ M%2 = 1 := by
  obtain ⟨n,M,_,_,eq,free⟩ := extract (p := 2) (by decide) pos
  exact ⟨n,M,eq,by omega⟩

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp

variable {G B I : Type} [Ab G] [Ab B] {N p a : Nat}
variable {gs : List G} {x : G}

theorem times_mem (h : Combo gs x) (n : Nat) : Combo gs (mulN x n) := by
  induction n with
  | zero => exact Combo.zero _
  | succ n ih => exact ih.add h

theorem neg_mem (pos : 0 < N) (kill : ∀ y : G, mulN y N = 0)
    (h : Combo gs x) : Combo gs (-x) := by
  rw [← negative_action pos (kill x)]
  exact times_mem h _

theorem cons_mem (b : G) (h : Combo gs x) : Combo (b::gs) x :=
  ⟨0,x,h,(Ab.zero_add x).symm⟩

theorem mem_combo (h : x ∈ gs) : Combo gs x := by
  induction gs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with eq | tail
    · exact ⟨1,0,Combo.zero _,by simp [eq,mulN]⟩
    · exact cons_mem b (ih tail)

theorem transfer {bs : List G} (h : Combo gs x)
    (all : ∀ y, y ∈ gs → Combo bs y) : Combo bs x := by
  induction gs generalizing x with
  | nil =>
    have z : x = 0 := h
    rw [z];exact Combo.zero _
  | cons g gs ih =>
    obtain ⟨n,y,hy,rfl⟩ := h
    exact (times_mem (all g (by simp)) n).add (ih hy (fun u hu =>
      all u (List.mem_cons_of_mem _ hu)))

theorem map_times (L : G → B) (origin : L 0 = 0)
    (add : ∀ u v, L (u+v) = L u + L v) (x : G) (n : Nat) :
    L (mulN x n) = mulN (L x) n := by
  induction n with
  | zero => exact origin
  | succ n ih => rw [mulN,add,ih,mulN]

theorem map_combo (L : G → B) (origin : L 0 = 0)
    (add : ∀ u v, L (u+v) = L u + L v) (h : Combo gs x) :
    Combo (gs.map L) (L x) := by
  induction gs generalizing x with
  | nil =>
    have z : x = 0 := h
    exact (congrArg L z).trans origin
  | cons g gs ih =>
    obtain ⟨n,y,hy,rfl⟩ := h
    exact ⟨n,L y,ih hy,by rw [add,map_times L origin add]⟩

theorem scale_combo (n : Nat) (h : Combo gs x) :
    Combo (gs.map (fun v => mulN v n)) (mulN x n) :=
  map_combo (fun v => mulN v n) (mulN_zero n) (fun u v => mulN_sum u v n) h

def HasUnits (p : Nat) : Prop :=
  ∀ a m : Nat, ¬p ∣ m → ∃ u v : Nat, m*u = 1+p^a*v

theorem pivot (unit : HasUnits p) (seed : I) (x : G) (c : I → Nat)
    (h : mulN x (p^a) = 0) :
    ∃ i : I, ∀ j, ∃ n, mulN x (c j) = mulN (mulN x (c i)) n := by
  induction a generalizing x c with
  | zero =>
    have z : x = 0 := by simpa [mulN] using h
    subst x
    exact ⟨seed,fun j => ⟨0,by rw [mulN_zero,mulN]⟩⟩
  | succ a ih =>
    by_cases all : ∀ i, p ∣ c i
    · let d (i : I) := c i / p
      have eq (i : I) : mulN x (c i) = mulN (mulN x p) (d i) := by
        rw [← mulN_mul,show p*d i = c i from Nat.mul_div_cancel' (all i)]
      have less : mulN (mulN x p) (p^a) = 0 := by
        rw [← mulN_mul,Nat.mul_comm,← Nat.pow_succ,h]
      obtain ⟨i,hi⟩ := ih (mulN x p) d less
      refine ⟨i,fun j => ?_⟩
      obtain ⟨n,hn⟩ := hi j
      exact ⟨n,by rw [eq j,eq i,hn]⟩
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp all
      obtain ⟨u,v,hu⟩ := unit (a+1) (c i) hi
      have back : mulN (mulN x (c i)) u = x := by
        rw [← mulN_mul,hu,mulN_add,mulN_mul x (p^(a+1)),h,mulN_zero,add_zero]
        simp [mulN]
      exact ⟨i,fun j => ⟨u*c j,by rw [mulN_mul _ u,back]⟩⟩

def Selected (f : I → G) (r : Nat) : Prop :=
  ∃ js : List I, js.length ≤ r ∧ ∀ i, Combo (js.map f) (f i)

theorem restore (pos : 0 < N) (kill : ∀ y : G, mulN y N = 0)
    (f : I → G) (t : I) (d : I → Nat) {r : Nat}
    (h : Selected (fun i => f i + -mulN (f t) (d i)) r) :
    Selected f (r+1) := by
  obtain ⟨js,sz,span⟩ := h
  refine ⟨t::js,by simp [sz],?_⟩
  have top : Combo ((t::js).map f) (f t) := mem_combo (by simp)
  intro i
  have res : Combo ((t::js).map f) (f i + -mulN (f t) (d i)) := by
    apply transfer (span i)
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have own : Combo ((t::js).map f) (f j) :=
      mem_combo (List.mem_map.mpr ⟨j,List.mem_cons_of_mem _ hj,rfl⟩)
    exact own.add (neg_mem pos kill (times_mem top _))
  have sum := res.add (times_mem top (d i))
  rwa [Ab.assoc,Ab.neg_add,add_zero] at sum

theorem choose_support (pos : 0 < N) (kill : ∀ y : G, mulN y N = 0)
    (unit : HasUnits p) (f : I → G)
    (bounded : ∀ g, g ∈ gs → mulN g (p^a) = 0)
    (span : ∀ i, Combo gs (f i)) : Selected f gs.length := by
  induction gs generalizing f with
  | nil => exact ⟨[],Nat.le_refl 0,span⟩
  | cons g gs ih =>
    by_cases nonempty : Nonempty I
    · obtain ⟨seed⟩ := nonempty
      have coords (i : I) : ∃ c : Nat, ∃ y, Combo gs y ∧ f i = mulN g c + y := span i
      let c (i : I) := Classical.choose (coords i)
      have tail (i : I) : ∃ y, Combo gs y ∧ f i = mulN g (c i) + y :=
        Classical.choose_spec (coords i)
      obtain ⟨t,divides⟩ := pivot unit seed g c (bounded g (by simp))
      let d (i : I) := Classical.choose (divides i)
      apply restore pos kill f t d
      apply ih _ (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
      intro i
      obtain ⟨u,hu,eu⟩ := tail i
      obtain ⟨v,hv,ev⟩ := tail t
      have hdiv : mulN g (c i) = mulN (mulN g (c t)) (d i) :=
        Classical.choose_spec (divides i)
      rw [eu,ev,mulN_sum,neg_sum,← hdiv]
      rw [show mulN g (c i) + u + (-mulN g (c i) + -mulN v (d i)) =
           (mulN g (c i) + -mulN g (c i)) + (u + -mulN v (d i)) by ac_rfl,
          add_neg,Ab.zero_add]
      exact hu.add (neg_mem pos kill (times_mem hv _))
    · exact ⟨[],Nat.zero_le _,fun i => False.elim (nonempty ⟨i⟩)⟩

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {G I : Type} [Ab G] {p a b N r : Nat} {gs : List G}

theorem IsPrime.units (hp : IsPrime p) : HasUnits p := by
  intro n m free
  have pos : 0 < m := Nat.pos_of_ne_zero (fun z => free (by simp [z]))
  exact inverse pos (Nat.pow_pos (Nat.lt_trans (by decide) hp.1))
    ((hp.coprime free).symm.pow_right _)

theorem scale_annihilator (x : G) (k : Nat) (h : mulN x N = 0) :
    mulN (mulN x k) N = 0 := by
  rw [← mulN_mul,Nat.mul_comm,mulN_mul,h,mulN_zero]

theorem cut (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b) :
    ∃ u v : Nat, ∀ x : G, mulN x (a*b) = 0 →
      mulN (mulN x u) a = 0 ∧ mulN (mulN x v) b = 0 ∧
      mulN x u + mulN x v = x := by
  obtain ⟨c,d,hcd⟩ := inverse hb ha co.symm
  have pos := Nat.mul_pos ha hb
  refine ⟨b*c,(a*d)*(a*b-1),?_⟩
  intro x h
  have h1 : mulN (mulN x (b*c)) a = 0 := by
    rw [← mulN_mul,show b*c*a = (a*b)*c by ac_rfl,mulN_mul,h,mulN_zero]
  have h2 : mulN (mulN x (a*d)) b = 0 := by
    rw [← mulN_mul,show a*d*b = (a*b)*d by ac_rfl,mulN_mul,h,mulN_zero]
  have neg : mulN x ((a*d)*(a*b-1)) = -mulN x (a*d) := by
    rw [mulN_mul,negative_action pos (scale_annihilator x (a*d) h)]
  refine ⟨h1,by rw [neg,mulN_neg,h2];exact (neg_unique (Ab.zero_add _)).symm,?_⟩
  rw [neg,hcd,mulN_add,Ab.assoc,add_neg,add_zero]
  simp [mulN]

theorem primary_keys (pos : 0 < N) :
    ∃ ks : List Nat,
      (∀ x : G, mulN x N = 0 → total (fun k => mulN x k) ks = x) ∧
      ∀ k, k ∈ ks → ∃ p a : Nat, IsPrime p ∧
        ∀ x : G, mulN x N = 0 → mulN (mulN x k) (p^a) = 0 := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases single : N = 1
    · subst N
      exact ⟨[],fun x h => by simpa [mulN,total] using h.symm,by simp⟩
    obtain ⟨p,a,m,hp,_,mp,lt,eq,co⟩ := factor (show 1 < N by omega)
    obtain ⟨u,v,h⟩ := cut (G := G) (Nat.pow_pos (Nat.lt_trans (by decide) hp.1)) mp co
    obtain ⟨ls,rebuild,good⟩ := ih m lt mp
    refine ⟨u :: ls.map (fun k => v*k),?_,?_⟩
    · intro x hx
      obtain ⟨_,hv,rep⟩ := h x (by rwa [← eq])
      have push (l : List Nat) : total (fun k => mulN x k) (l.map (fun k => v*k)) =
          total (fun k => mulN (mulN x v) k) l := by
        induction l with
        | nil => rfl
        | cons z l ihl => simp only [List.map_cons,total,mulN_mul x v,ihl]
      rw [total,push,rebuild _ hv,rep]
    · intro k member
      rcases List.mem_cons.mp member with first | tail
      · subst k
        exact ⟨p,a,hp,fun x hx => (h x (by rwa [← eq])).1⟩
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp tail
        obtain ⟨q,d,hq,kill⟩ := good z hz
        refine ⟨q,d,hq,?_⟩
        intro x hx
        rw [mulN_mul x v]
        exact kill _ (h x (by rwa [← eq])).2.1

theorem select_image (pos : 0 < N) (kill : ∀ x : G, mulN x N = 0)
    (size : gs.length ≤ r) (span : ∀ x, Combo gs x) (hp : IsPrime p)
    (k : Nat) (ann : ∀ x : G, mulN (mulN x k) (p^a) = 0) (f : I → G) :
    Selected (fun i => mulN (f i) k) r := by
  let bs := gs.map (fun x => mulN x k)
  have bound (x : G) (hx : x ∈ bs) : mulN x (p^a) = 0 := by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    exact ann g
  obtain ⟨js,sz,all⟩ := choose_support pos kill hp.units (fun i => mulN (f i) k)
    bound (fun i => scale_combo k (span (f i)))
  have le : bs.length ≤ r := by simpa [bs] using size
  exact ⟨js,Nat.le_trans sz le,all⟩

theorem blocks_exist (pos : 0 < N) (kill : ∀ x : G, mulN x N = 0)
    (size : gs.length ≤ r) (span : ∀ x, Combo gs x) (s : I → G) :
    Nonempty (Blocks s r) := by
  obtain ⟨ks,rebuild,good⟩ := primary_keys (G := G) pos
  refine ⟨⟨ks,fun i => rebuild (dbl (s i)) (kill _),?_⟩⟩
  intro k hk
  obtain ⟨p,a,hp,ann⟩ := good k hk
  exact select_image pos kill size span hp k (fun x => ann x (kill x))
    (fun i => dbl (s i))

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {G I : Type} [Ab G] {xs gs : List G} {r : Nat}

structure Period (G : Type) [Ab G] where
  N : Nat
  pos : 0 < N
  kill : ∀ x : G, mulN x N = 0

def FiniteList (G : Type) : Prop := ∃ xs : List G, ∀ x, x ∈ xs

def RankBound (G : Type) [Ab G] (r : Nat) : Prop :=
  ∃ gs : List G, gs.length ≤ r ∧ ∀ x : G,
    ∃ u v, Combo gs u ∧ Combo gs v ∧ x = u + -v

omit [Ab G] in
theorem pigeon (xs : List G) (covers : ∀ x, x ∈ xs) (f : Nat → G) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  apply Classical.byContradiction
  intro none
  have inj (i j : Nat) (h : f i = f j) : i = j := by
    have a : ¬i < j := fun lt => none ⟨i,j,lt,h⟩
    have b : ¬j < i := fun lt => none ⟨j,i,lt,h.symm⟩
    omega
  have unique (l : List Nat) (nd : l.Nodup) : (l.map f).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro member
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp member
      exact out ((inj i x eq) ▸ hi)
  have bad := (unique (List.range (xs.length+1)) List.nodup_range).length_le_of_subset
      (show (List.range (xs.length+1)).map f ⊆ xs from fun {x} _ => covers x)
  rw [List.length_map,List.length_range] at bad
  omega

theorem element_period (fin : FiniteList G) (x : G) :
    ∃ n : Nat, 0 < n ∧ mulN x n = 0 := by
  obtain ⟨l,hl⟩ := fin
  obtain ⟨i,j,gt,same⟩ := pigeon l hl (mulN x)
  refine ⟨j-i,by omega,?_⟩
  have h : mulN x i + mulN x (j-i) = mulN x i := by
    rw [← mulN_add,Nat.add_sub_of_le (by omega),same]
  calc
    _ = (-mulN x i + mulN x i) + mulN x (j-i) := by simp
    _ = 0 := by rw [Ab.assoc,h,Ab.neg_add]

theorem common_period (fin : FiniteList G) : Nonempty (Period G) := by
  have step (l : List G) : ∃ n : Nat, 0 < n ∧ ∀ x, x ∈ l → mulN x n = 0 := by
    induction l with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons y ys ih =>
      obtain ⟨m,mp,hm⟩ := ih
      obtain ⟨k,kp,hk⟩ := element_period fin y
      refine ⟨k*m,Nat.mul_pos kp mp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · rw [mulN_mul,hk,mulN_zero]
      · rw [Nat.mul_comm,mulN_mul,hm x tail,mulN_zero]
  obtain ⟨xs,all⟩ := fin
  obtain ⟨n,pos,kill⟩ := step xs
  exact ⟨⟨n,pos,fun x => kill x (all x)⟩⟩

theorem spanning (E : Period G) (bound : RankBound G r) :
    ∃ gs : List G, gs.length ≤ r ∧ ∀ x, Combo gs x := by
  obtain ⟨gs,sz,all⟩ := bound
  refine ⟨gs,sz,?_⟩
  intro x
  obtain ⟨u,v,hu,hv,rfl⟩ := all x
  exact hu.add (neg_mem E.pos E.kill hv)

theorem blocks_of_rank (fin : FiniteList G) (bound : RankBound G r) (s : I → G) :
    Nonempty (Blocks s r) := by
  obtain ⟨E⟩ := common_period fin
  obtain ⟨gs,sz,span⟩ := spanning E bound
  exact blocks_exist E.pos E.kill sz span s

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {G I : Type} [Ab G] {E : Period G} {f : I → G} {r : Nat}

def InSpan (f : I → G) (x : G) : Prop := ∃ w : List I, total f w = x

theorem InSpan.zero (f : I → G) : InSpan f 0 := ⟨[],rfl⟩

theorem InSpan.add {x y : G} (hx : InSpan f x) (hy : InSpan f y) :
    InSpan f (x+y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u++v,total_append f u v⟩

theorem InSpan.scale {x : G} (hx : InSpan f x) (k : Nat) : InSpan f (mulN x k) := by
  induction k with
  | zero => exact InSpan.zero _
  | succ k ih => exact ih.add hx

theorem InSpan.neg (E : Period G) {x : G} (hx : InSpan f x) : InSpan f (-x) := by
  rw [← negative_action E.pos (E.kill x)]
  exact hx.scale _

theorem total_scale (f : I → G) (w : List I) (k : Nat) :
    total (fun i => mulN (f i) k) w = mulN (total f w) k := by
  induction w with
  | nil => exact (mulN_zero k).symm
  | cons i w ih => rw [total,total,ih,mulN_sum]

structure Part (E : Period G) (f : I → G) where
  val : G
  member : InSpan f val

namespace Part

theorem ext {x y : Part E f} (h : x.val = y.val) : x = y := by
  cases x; cases y
  congr

instance : Ab (Part E f) where
  zero := ⟨0,InSpan.zero _⟩
  add x y := ⟨x.val+y.val,x.member.add y.member⟩
  neg x := ⟨-x.val,x.member.neg E⟩
  assoc x y z := ext (Ab.assoc x.val y.val z.val)
  comm x y := ext (Ab.comm x.val y.val)
  zero_add x := ext (Ab.zero_add x.val)
  neg_add x := ext (Ab.neg_add x.val)

def item (E : Period G) (f : I → G) (i : I) : Part E f :=
  ⟨f i,[i],add_zero _⟩

theorem val_total (w : List I) :
    (total (item E f) w).val = total f w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change f i + (total (item E f) w).val = f i + total f w
    rw [ih]

theorem val_scale (x : Part E f) (k : Nat) : (mulN x k).val = mulN x.val k :=
  map_times Part.val rfl (fun _ _ => rfl) x k

theorem generate (E : Period G) (f : I → G) : Generates (item E f) := by
  intro x
  obtain ⟨w,hw⟩ := x.member
  exact ⟨w,ext ((val_total w).trans hw)⟩

theorem kill {m : Nat} (ann : ∀ i, mulN (f i) m = 0) (x : Part E f) :
    mulN x m = 0 := by
  obtain ⟨w,hw⟩ := x.member
  apply ext
  rw [val_scale,← hw,← total_scale]
  simp only [ann,total_zero]
  rfl

theorem combo_back {bs : List (Part E f)} {x : Part E f}
    (h : Combo (bs.map Part.val) x.val) : Combo bs x := by
  induction bs generalizing x with
  | nil => exact ext (y := 0) h
  | cons g bs ih =>
    obtain ⟨n,u,hu,eq⟩ := h
    let v := x + -mulN g n
    have hv : v.val = u := by
      change x.val + -(mulN g n).val = u
      rw [val_scale,eq,Ab.comm (mulN g.val n),Ab.assoc,add_neg,add_zero]
    refine ⟨n,v,ih (by rwa [hv]),?_⟩
    change x = mulN g n + (x + -mulN g n)
    rw [Ab.comm x,← Ab.assoc,add_neg,Ab.zero_add]

theorem basis (E : Period G) (pick : Selected f r) :
    ∃ ps : List (Part E f), ps.length ≤ r ∧ ∀ x, Combo ps x := by
  obtain ⟨js,sz,h⟩ := pick
  refine ⟨js.map (item E f),by simpa using sz,?_⟩
  intro x
  apply combo_back
  rw [List.map_map]
  change Combo (js.map f) x.val
  obtain ⟨w,hw⟩ := x.member
  rw [← hw]
  clear hw
  induction w with
  | nil => exact Combo.zero _
  | cons i w ih => exact (h i).add ih
end Part
end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {G I : Type} [Ab G] {r : Nat} {gs : List G}

theorem two_prime : IsPrime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have pos := Nat.pos_of_dvd_of_pos hd (by decide)
  have le := Nat.le_of_dvd (by decide) hd
  omega

structure Axes (G : Type) [Ab G] where
  E : Period G
  n : Nat
  M : Nat
  odd : M%2 = 1
  form : E.N = 2^(n+1)*M
  u : Nat
  v : Nat
  left : ∀ x : G, mulN (mulN x u) (2^(n+1)) = 0
  right : ∀ x : G, mulN (mulN x v) M = 0
  split : ∀ x : G, mulN x u + mulN x v = x

theorem split_period (E : Period G) : ∃ L : Axes G, L.E.N = 2*E.N := by
  obtain ⟨n,M,eq,odd⟩ := split_even E.pos
  have pos : 0 < M := by omega
  have co := (two_prime.coprime (m := M) (by omega)).pow_left (n+1)
  obtain ⟨u,v,h⟩ := cut (G := G) (Nat.pow_pos (by decide)) pos co
  have form : 2*E.N = 2^(n+1)*M := by rw [eq,Nat.pow_succ',Nat.mul_assoc]
  have kill (x : G) : mulN x (2*E.N) = 0 := by
    rw [Nat.mul_comm,mulN_mul,E.kill,mulN_zero]
  have k (x : G) : mulN x (2^(n+1)*M) = 0 := by rw [← form,kill]
  exact ⟨⟨⟨2*E.N,Nat.mul_pos (by decide) E.pos,kill⟩,n,M,odd,form,u,v,
    fun x => (h x (k x)).1,fun x => (h x (k x)).2.1,fun x => (h x (k x)).2.2⟩,rfl⟩

def Orbit (s : I → G) (N : Nat) : Prop :=
  ∀ i k, Nat.Coprime k N → ∃ j, s j = mulN (s i) k

namespace Axes
variable (L : Axes G) (s : I → G)

abbrev P := Part L.E (fun i => mulN (s i) L.u)
abbrev O := Part L.E (fun i => mulN (s i) L.v)

def data : Data I (L.P s) (L.O s) where
  p := Part.item _ _
  o := Part.item _ _
  bit _ := false

def coordinates : Coordinates (L.data s) s where
  inc x y := x.val + y.val
  zero := Ab.zero_add _
  add x y u v := by
    change x.val+y.val+(u.val+v.val) = x.val+u.val+(y.val+v.val)
    ac_rfl
  repr i := (L.split (s i)).symm

theorem kp (x : L.P s) : powTwo (L.n+1) x = 0 := by
  rw [← mulN_two_pow]
  exact Part.kill (fun i => L.left (s i)) x

theorem ko (x : L.O s) : mulN x L.M = 0 :=
  Part.kill (fun i => L.right (s i)) x

theorem gen : Generates (L.data s).p := Part.generate _ _
theorem gen_odd : Generates (L.data s).o := Part.generate _ _

theorem basis (size : gs.length ≤ r) (span : ∀ x, Combo gs x) :
    ∃ ps : List (L.P s), ps.length ≤ r ∧ ∀ x, Combo ps x :=
  Part.basis L.E (select_image L.E.pos L.E.kill size span two_prime L.u L.left s)

theorem closed (raw : Orbit s L.E.N) : Closed (L.data s) (2^(L.n+1)*L.M) := by
  intro i k hk
  obtain ⟨j,hj⟩ := raw i k (by rwa [L.form])
  have h (m : Nat) : mulN (s j) m = mulN (mulN (s i) m) k := by
    rw [hj,← mulN_mul,Nat.mul_comm,mulN_mul]
  refine ⟨j,FiveSpots.Fourier.Gluing.Decomp.Part.ext ?_,FiveSpots.Fourier.Gluing.Decomp.Part.ext ?_⟩
  · rw [Part.val_scale];exact h L.u
  · rw [Part.val_scale];exact h L.v

theorem range (x : G) :
    InSpan s x ↔ ∃ p : L.P s, ∃ o : L.O s, p.val + o.val = x := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨⟨_,w,total_scale s w L.u⟩,⟨_,w,total_scale s w L.v⟩,L.split _⟩
  · rintro ⟨p,o,rfl⟩
    obtain ⟨w,hw⟩ := p.member
    obtain ⟨z,hz⟩ := o.member
    rw [← hw,← hz,total_scale,total_scale]
    exact ((show InSpan s (total s w) from ⟨w,rfl⟩).scale _).add
      ((show InSpan s (total s z) from ⟨z,rfl⟩).scale _)

theorem intersection (x : G) (hp : mulN x (2^(L.n+1)) = 0)
    (ho : mulN x L.M = 0) : x = 0 := by
  obtain ⟨k,t,h⟩ := invert_odd L.odd (L.n+1)
  have h0 : mulN x (L.M*k) = 0 := by rw [mulN_mul,ho,mulN_zero]
  rw [h,mulN_add,mulN_mul x (2^(L.n+1)),hp,mulN_zero,add_zero] at h0
  simpa [mulN] using h0

theorem unique (p q : L.P s) (o t : L.O s)
    (eq : p.val+o.val = q.val+t.val) : p = q ∧ o = t := by
  have diff : p.val + -q.val = t.val + -o.val := by
    calc
      _ = p.val + o.val + (-q.val + -o.val) := by
        rw [show p.val+o.val+(-q.val + -o.val) =
           p.val + -q.val + (o.val + -o.val) by ac_rfl,add_neg,add_zero]
      _ = _ := by
        rw [eq,show q.val+t.val+(-q.val + -o.val) =
          q.val + -q.val + (t.val + -o.val) by ac_rfl,add_neg,Ab.zero_add]
  have hp (u : L.P s) : mulN u.val (2^(L.n+1)) = 0 := by
    rw [← Part.val_scale,mulN_two_pow,L.kp];rfl
  have ho (u : L.O s) : mulN u.val L.M = 0 := by
    rw [← Part.val_scale,L.ko];rfl
  have z := L.intersection (p.val + -q.val)
    (by rw [mulN_sum,mulN_neg,hp,hp,add_neg])
    (by rw [diff,mulN_sum,mulN_neg,ho,ho,add_neg])
  exact ⟨FiveSpots.Fourier.Gluing.Decomp.Part.ext (add_eq_zero z),FiveSpots.Fourier.Gluing.Decomp.Part.ext (add_eq_zero (diff.symm.trans z)).symm⟩
end Axes
end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {Z G A : Type} [Ab Z] [Ab G] [Ab A] {r : Nat}

structure Pairing (Z G A : Type) [Ab Z] [Ab G] [Ab A] where
  ev : G → Z → A
  left : ∀ x y z, ev (x+y) z = ev x z + ev y z
  right : ∀ x z w, ev x (z+w) = ev x z + ev x w
  separates : ∀ x, (∀ z, ev x z = 0) → x = 0

def CyclicTorsion (A : Type) [Ab A] : Prop :=
  ∀ N : Nat, 0 < N → ∃ c : A, mulN c N = 0 ∧
    ∀ x : A, mulN x N = 0 → ∃ j : Nat, x = mulN c j

theorem linear_zero (f : G → A) (h : ∀ x y, f (x+y) = f x + f y) :
    f 0 = 0 := by
  have eq := h 0 0
  rw [Ab.zero_add] at eq
  have aux := congrArg (fun a => -(f 0) + a) eq
  change -(f 0) + f 0 = -(f 0) + (f 0 + f 0) at aux
  rw [← Ab.assoc,Ab.neg_add,Ab.zero_add] at aux
  exact aux.symm

theorem linear_neg (f : G → A) (h : ∀ x y, f (x+y) = f x + f y) (x : G) :
    f (-x) = -f x := by
  apply neg_unique
  rw [← h,add_neg,linear_zero f h]

namespace Pairing
variable (B : Pairing Z G A)

theorem on_multiples (x : G) (z : Z) (n : Nat) :
    B.ev (mulN x n) z = B.ev x (mulN z n) := by
  have l (u v) := B.left u v z
  have rgt := B.right x
  exact (map_times (fun t => B.ev t z) (linear_zero (fun t => B.ev t z) l) l x n).trans
    (map_times (B.ev x) (linear_zero _ rgt) rgt z n).symm

def period (E : Period Z) : Period G where
  N := E.N
  pos := E.pos
  kill x := B.separates _ (fun z => by
    rw [B.on_multiples,E.kill,linear_zero (B.ev x) (B.right x)])

theorem test_generators {zs : List Z} (span : ∀ z, Combo zs z) (x : G)
    (test : ∀ z, z ∈ zs → B.ev x z = 0) : x = 0 := by
  apply B.separates
  intro z
  have extend (l : List Z) (zero : ∀ y, y ∈ l → B.ev x y = 0) (v : Z)
      (hv : Combo l v) : B.ev x v = 0 := by
    induction l generalizing v with
    | nil =>
      have hz : v = 0 := hv
      rw [hz]; exact linear_zero _ (B.right x)
    | cons y l ih =>
      obtain ⟨m,w,hw,rfl⟩ := hv
      rw [B.right,map_times (B.ev x) (linear_zero _ (B.right x)) (B.right x),
        zero y (by simp),mulN_zero,Ab.zero_add]
      exact ih (fun t ht => zero t (List.mem_cons_of_mem _ ht)) w hw
  exact extend zs test z (span z)

theorem values (E : Period Z) (cyc : CyclicTorsion A) :
    ∃ c : A, ∀ x z, ∃ j, B.ev x z = mulN c j := by
  obtain ⟨c,_,hc⟩ := cyc E.N E.pos
  refine ⟨c,fun x z => hc _ ?_⟩
  rw [← map_times (B.ev x) (linear_zero _ (B.right x)) (B.right x),E.kill,
    linear_zero _ (B.right x)]

theorem one_pivot {c : A} (values : ∀ x z, ∃ j, B.ev x z = mulN c j)
    (S : G → Prop) (zero : S 0)
    (sub : ∀ x y, S x → S y → S (x + -y)) (z : Z) :
    ∃ t : G, S t ∧ ∀ x, S x → ∃ m : Nat,
      S (x + -mulN t m) ∧ B.ev (x + -mulN t m) z = 0 := by
  have hz : B.ev 0 z = 0 := linear_zero (fun y => B.ev y z) (fun a b => B.left a b z)
  have times (t : G) (ht : S t) (m : Nat) : S (mulN t m) := by
    induction m with
    | zero => exact zero
    | succ m ih =>
      have nh := sub 0 t zero ht
      rw [Ab.zero_add] at nh
      have h := sub _ _ ih nh
      rw [neg_neg] at h
      exact h
  let hit (k : Nat) := 0 < k ∧ ∃ x : G, S x ∧ B.ev x z = mulN c k
  by_cases some : ∃ k, hit k
  · obtain ⟨n,hn⟩ := some
    obtain ⟨d,⟨pos,t,ht,et⟩,least⟩ := least_hit n hn
    refine ⟨t,ht,?_⟩
    intro x hx
    obtain ⟨j,hj⟩ := values x z
    have inside := sub _ _ hx (times t ht (j/d))
    have add (u v) := B.left u v z
    have h : B.ev (x + -mulN t (j/d)) z = mulN c (j%d) := by
      rw [B.left,linear_neg (fun u => B.ev u z) add,
          map_times (fun u => B.ev u z) hz add,et,← mulN_mul,hj]
      have split : mulN c j = mulN c (j%d) + mulN c (d*(j/d)) := by
        rw [← mulN_add,Nat.mod_add_div]
      rw [split,Ab.assoc,add_neg,add_zero]
    have small : j%d = 0 := by
      by_cases eq : j%d = 0
      · exact eq
      · have bad := least _ ⟨Nat.pos_of_ne_zero eq,_,inside,h⟩
        exact False.elim ((Nat.not_le_of_gt (Nat.mod_lt j pos)) bad)
    exact ⟨j/d,inside,by rw [h,small,mulN]⟩
  · refine ⟨0,zero,?_⟩
    intro x hx
    obtain ⟨j,hj⟩ := values x z
    have eq : j = 0 := by
      by_cases e : j = 0
      · exact e
      · exact False.elim (some ⟨j,Nat.pos_of_ne_zero e,x,hx,hj⟩)
    have neg0 : -(0 : G) = 0 := (neg_unique (Ab.zero_add _)).symm
    exact ⟨0,by rw [mulN,neg0,add_zero];exact hx,by rw [mulN,neg0,add_zero,hj,eq,mulN]⟩

theorem eliminate {c : A} (vals : ∀ x z, ∃ j, B.ev x z = mulN c j)
    (zs : List Z) (S : G → Prop) (zero : S 0)
    (sub : ∀ x y, S x → S y → S (x + -y))
    (sep : ∀ x, S x → (∀ z, z ∈ zs → B.ev x z = 0) → x = 0) :
    ∃ gs : List G, gs.length ≤ zs.length ∧ ∀ x, S x → Combo gs x := by
  induction zs generalizing S with
  | nil => exact ⟨[],Nat.le_refl _,fun x hx => sep x hx (by simp)⟩
  | cons z zs ih =>
    obtain ⟨t,_,step⟩ := B.one_pivot vals S zero sub z
    let U (x : G) := S x ∧ B.ev x z = 0
    have add (u v) := B.left u v z
    have uz : U 0 := ⟨zero,linear_zero (fun y => B.ev y z) add⟩
    have us (x y) (hx : U x) (hy : U y) : U (x + -y) := by
      exact ⟨sub _ _ hx.1 hy.1,by rw [B.left,linear_neg (fun u => B.ev u z) add,
        hx.2,hy.2,add_neg]⟩
    have tail (x) (hx : U x) (h : ∀ y, y ∈ zs → B.ev x y = 0) : x = 0 := by
      apply sep x hx.1
      intro y hy
      rcases List.mem_cons.mp hy with rfl | e
      · exact hx.2
      · exact h y e
    obtain ⟨gs,sz,span⟩ := ih U uz us tail
    refine ⟨t::gs,by simpa using sz,?_⟩
    intro x hx
    obtain ⟨m,h1,h2⟩ := step x hx
    refine ⟨m,_,span _ ⟨h1,h2⟩,?_⟩
    rw [Ab.comm (mulN t m),Ab.assoc (x) (-mulN t m),Ab.neg_add,add_zero]

include B in
theorem generators (E : Period Z) (rank : RankBound Z r) (cyc : CyclicTorsion A) :
    ∃ gs : List G, gs.length ≤ r ∧ ∀ x, Combo gs x := by
  obtain ⟨zs,sz,span⟩ := spanning E rank
  obtain ⟨c,vals⟩ := B.values E cyc
  obtain ⟨gs,le,all⟩ := B.eliminate vals zs (fun _ => True) trivial
    (fun _ _ _ _ => trivial) (fun x _ h => B.test_generators span x h)
  exact ⟨gs,Nat.le_trans le sz,fun x => all x trivial⟩

end Pairing
end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {A R : Type} [Ab A] [Coeff R] [OfNat R 1]

theorem enc_inj (e : Encoding A R) {x y : A} (eq : e.val x = e.val y) : x = y := by
  apply add_eq_zero
  apply e.faithful
  rw [e.add,eq,← e.add,add_neg,e.zero]

def Monic : Nat → (R → R) → Prop
  | 0, f => ∀ x, f x = 1
  | n+1, f => ∃ (g : R → R) (c : R), Monic n g ∧ ∀ x, f x = x * g x + c

def power (x : R) : Nat → R
  | 0 => 1
  | n+1 => x * power x n

theorem power_monic (n : Nat) : Monic n (fun x : R => power x n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact ⟨_,0,ih,fun _ => (add_zero _).symm⟩

theorem power_enc (e : Encoding A R) (x : A) (n : Nat) :
    e.val (mulN x n) = power (e.val x) n := by
  induction n with
  | zero => exact e.zero
  | succ n ih => rw [mulN,e.add,ih,power,Coeff.mul_comm]

variable [Law R]

omit [OfNat R 1] [Law R] in
theorem right_dist (x y z : R) : x*(y+z) = x*y + x*z := by
  rw [Coeff.mul_comm,Coeff.distrib,Coeff.mul_comm y,Coeff.mul_comm z]

theorem divide {n : Nat} {f : R → R} (mono : Monic (n+1) f) (a : R) :
    ∃ q : R → R, Monic n q ∧ ∀ x, f x = (x + -a)*q x + f a := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,c,hg,hf⟩ := mono
    have const (x : R) : g x = 1 := hg x
    refine ⟨fun _ => 1,fun _ => rfl,?_⟩
    intro x
    rw [hf,hf,const,const,System.right_one,System.right_one,System.right_one,
      Ab.assoc x,← Ab.assoc (-a),Ab.neg_add,Ab.zero_add]
  | succ n ih =>
    obtain ⟨g,c,hg,hf⟩ := mono
    obtain ⟨q,hq,div⟩ := ih hg
    refine ⟨fun x => x*q x + g a,⟨q,g a,hq,fun _ => rfl⟩,?_⟩
    intro x
    have swap : x*((x + -a)*q x) = (x + -a)*(x*q x) := by
      rw [← Law.assoc,Coeff.mul_comm x (x + -a),Law.assoc]
    rw [hf x,hf a,div x,right_dist x,swap,right_dist (x + -a),
      Coeff.distrib x (-a) (g a),neg_mul,Ab.assoc,Ab.assoc,Ab.assoc (x*g a),
      ← Ab.assoc (-(a*g a)),Ab.neg_add,Ab.zero_add]

theorem root_count {n : Nat} {f : R → R} (ne : (1 : R) ≠ 0)
    (e : Encoding A R) (mono : Monic n f) (l : List A) (nd : l.Nodup)
    (zero : ∀ z, z ∈ l → f (e.val z) = 0) : l.length ≤ n := by
  induction l generalizing n f with
  | nil => exact Nat.zero_le _
  | cons z l ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have hz := zero z (by simp)
    cases n with
    | zero =>
      have one : f (e.val z) = 1 := mono _
      exact False.elim (ne (one.symm.trans hz))
    | succ n =>
      obtain ⟨q,hq,div⟩ := divide mono (e.val z)
      apply Nat.succ_le_succ
      apply ih hq tail
      intro x hx
      have notsame : e.val x + -e.val z ≠ 0 := by
        intro h
        exact out (enc_inj e (add_eq_zero h) ▸ hx)
      have h := zero x (List.mem_cons_of_mem _ hx)
      rw [div,hz,add_zero] at h
      exact Law.cancel notsame (h.trans (by rw [Coeff.mul_comm,mul_zero_left]))

theorem torsion_count (e : Encoding A R) {n : Nat} (pos : 0 < n)
    (l : List A) (nd : l.Nodup) (kill : ∀ z, z ∈ l → mulN z n = 0) :
    l.length ≤ n := by
  by_cases one : (1 : R) = 0
  · have all (x : A) : x = 0 := e.faithful _ (by
      rw [← Law.one (e.val x),one,mul_zero_left])
    have sub : l ⊆ [(0 : A)] := fun {x} _ => by simp [all x]
    exact Nat.le_trans (nd.length_le_of_subset sub) pos
  cases n with
  | zero => omega
  | succ n =>
    have mono : Monic (n+1) (fun x : R => power x (n+1) + -1) :=
      ⟨_, -1,power_monic n,fun _ => rfl⟩
    exact root_count one e mono l nd (fun z hz => by rw [← power_enc,kill z hz,e.zero,add_neg])

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {A R : Type} [Ab A] {p m n : Nat}

theorem multiples_distinct (hp : IsPrime p) {z : A} (nz : z ≠ 0) (hz : mulN z p = 0)
    {i j : Nat} (lt : i < j) (top : j < p) (eq : mulN z i = mulN z j) : False := by
  have vanish : mulN z (j-i) = 0 := by
    have t : mulN z i + mulN z (j-i) = mulN z i := by
      rw [← mulN_add,Nat.add_sub_of_le (by omega),eq]
    calc
      _ = (-mulN z i + mulN z i) + mulN z (j-i) := by simp
      _ = 0 := by rw [Ab.assoc,t,Ab.neg_add]
  have pos : 0 < j-i := by omega
  have free : ¬p ∣ j-i := fun dv => (by have := Nat.le_of_dvd pos dv;omega)
  obtain ⟨u,v,h⟩ := inverse pos (by omega) (hp.coprime free).symm
  have h0 : mulN z ((j-i)*u) = 0 := by rw [mulN_mul,vanish,mulN_zero]
  rw [h,mulN_add,mulN_mul z p,hz,mulN_zero,add_zero] at h0
  exact nz (by simpa [mulN] using h0)

theorem prime_multiples (hp : IsPrime p) {z : A} (nz : z ≠ 0) (hz : mulN z p = 0) :
    ((List.range p).map (mulN z)).Nodup := by
  have aux (l : List Nat) (nd : l.Nodup) (all : ∀ i, i ∈ l → i < p) :
      (l.map (mulN z)).Nodup := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_,ih tail (fun y hy => all _ (List.mem_cons_of_mem _ hy))⟩
      intro mem
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      have ne : j ≠ i := fun he => out (he ▸ hj)
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact multiples_distinct hp nz hz lt (all i (by simp)) eq
      · exact multiples_distinct hp nz hz gt (all j (by simp [hj])) eq.symm
  exact aux _ List.nodup_range (fun _ h => List.mem_range.mp h)

def CyclicAt (A : Type) [Ab A] (N : Nat) :=
  ∃ z : A, mulN z N = 0 ∧ ∀ x : A, mulN x N = 0 → ∃ j, x = mulN z j

theorem combine_cyclic (hp : 0 < p) (hm : 0 < m) (co : Nat.Coprime p m)
    (left : CyclicAt A p) (right : CyclicAt A m) : CyclicAt A (p*m) := by
  obtain ⟨a,ha,ga⟩ := left
  obtain ⟨b,hb,gb⟩ := right
  obtain ⟨u,v,split⟩ := cut (G := A) hp hm co
  have restore {d q : Nat} (hd : 0 < d) (hq : 0 < q) (cop : Nat.Coprime q d)
      (z w : A) (hz : mulN z d = 0) (hw : mulN w q = 0) :
      ∃ i, mulN (z+w) i = z := by
    obtain ⟨i,j,e⟩ := inverse hq hd cop
    refine ⟨q*i,?_⟩
    rw [mulN_sum,mulN_mul w q,hw,mulN_zero,add_zero,e,mulN_add,mulN_mul z d,hz,
      mulN_zero,add_zero]
    simp [mulN]
  obtain ⟨j,hj⟩ := restore hp hm co.symm a b ha hb
  obtain ⟨k,hk⟩ := restore hm hp co b a hb ha
  rw [Ab.comm b a] at hk
  refine ⟨a+b,?_,?_⟩
  · rw [mulN_sum,mulN_mul a,ha,mulN_zero,Ab.zero_add,Nat.mul_comm,mulN_mul b,hb,mulN_zero]
  · intro x hx
    obtain ⟨hu,hv,eq⟩ := split x hx
    obtain ⟨q,hq⟩ := ga _ hu
    obtain ⟨r,hr⟩ := gb _ hv
    exact ⟨j*q+k*r,by rw [mulN_add,mulN_mul _ j,mulN_mul _ k,hj,hk,← hq,← hr,eq]⟩

theorem repeat_cyclic (roots : Roots A) (pos : 0 < p)
    (dv : p ∣ m) (h : CyclicAt A m) : CyclicAt A (p*m) := by
  obtain ⟨c,hc,makes⟩ := h
  obtain ⟨d,hd⟩ := roots p pos c
  refine ⟨d,by rw [mulN_mul,hd,hc],?_⟩
  intro x hx
  rw [mulN_mul] at hx
  obtain ⟨k,hk⟩ := makes _ hx
  have rem : mulN (x + -mulN d k) p = 0 := by
    rw [mulN_sum,mulN_neg,← mulN_mul,Nat.mul_comm k p,mulN_mul d p,hd,hk,add_neg]
  have small : mulN (x + -mulN d k) m = 0 := by
    obtain ⟨j,rfl⟩ := dv
    rw [mulN_mul,rem,mulN_zero]
  obtain ⟨j,hj⟩ := makes _ small
  refine ⟨p*j+k,?_⟩
  rw [mulN_add,mulN_mul d p,hd,← hj,Ab.assoc,Ab.neg_add,add_zero]

variable [Coeff R] [OfNat R 1] [Law R]

theorem cyclic_prime (e : Encoding A R) (hp : IsPrime p) : CyclicAt A p := by
  by_cases some : ∃ z : A, z ≠ 0 ∧ mulN z p = 0
  · obtain ⟨z,nz,hz⟩ := some
    refine ⟨z,hz,?_⟩
    intro x hx
    let l := (List.range p).map (mulN z)
    have mem : x ∈ l := by
      apply Classical.byContradiction
      intro out
      have all (y) (hy : y ∈ x::l) : mulN y p = 0 := by
        rcases List.mem_cons.mp hy with rfl | inList
        · exact hx
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inList
          exact scale_annihilator _ i hz
      have bound := torsion_count e (Nat.lt_trans (by decide) hp.1) (x::l)
        (List.nodup_cons.mpr ⟨out,prime_multiples hp nz hz⟩) all
      simp only [l,List.length_cons,List.length_map,List.length_range] at bound
      omega
    obtain ⟨i,_,hi⟩ := List.mem_map.mp mem
    exact ⟨i,hi.symm⟩
  · refine ⟨0,mulN_zero _,?_⟩
    intro x hx
    by_cases z : x = 0
    · exact ⟨0,z⟩
    · exact False.elim (some ⟨x,z,hx⟩)

theorem cyclic_torsion (e : Encoding A R) (roots : Roots A) : CyclicTorsion A := by
  intro N pos
  change CyclicAt A N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases single : N = 1
    · subst N
      exact ⟨0,mulN_zero _,fun x hx => ⟨0,by simpa [mulN] using hx⟩⟩
    obtain ⟨p,hp,dv⟩ := prime_factor (show 1 < N by omega)
    have pp : 0 < p := Nat.lt_trans (by decide) hp.1
    have mp := Nat.div_pos (Nat.le_of_dvd pos dv) pp
    have sub := ih (N/p) (Nat.div_lt_self pos hp.1) mp
    have full : CyclicAt A (p*(N/p)) := by
      by_cases repeated : p ∣ N/p
      · exact repeat_cyclic roots pp repeated sub
      · exact combine_cyclic pp mp (hp.coprime repeated) (cyclic_prime e hp) sub
    rwa [Nat.mul_div_cancel' dv] at full

theorem unique_minus (e : Encoding A R) : UniqueMinus A := by
  intro x y hx hy nx ny
  apply Classical.byContradiction
  intro ne
  have nd : [x,y,0].Nodup := by simp [nx,ny,ne]
  have all (z) (h : z ∈ [x,y,0]) : mulN z 2 = 0 := by
    change mulN z (1+1) = 0
    rw [mulN_add,show mulN z 1 = z by simp [mulN]]
    change dbl z = 0
    simp at h
    rcases h with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact dbl_zero
  have bad := torsion_count e (by decide : 0 < 2) _ nd all
  exact (by decide : ¬3 ≤ 2) bad

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Gluing.Decomp
variable {G I A Z X R : Type} [Ab G] [Ab A] [Ab Z] [Ab X] [Coeff R]
variable {r : Nat} {s : I → G} {ρ : I → A}

def UnitClosed (s : I → G) : Prop :=
  ∀ (i : I) (k a : Nat), mulN (mulN (s i) k) a = s i →
    ∃ j, s j = mulN (s i) k

theorem orbit_of_closed (C : UnitClosed s) (E : Period G) : Orbit s E.N := by
  intro i k hk
  by_cases zero : k = 0
  · subst k
    have one := hk.gcd_eq_one
    rw [Nat.gcd_zero_left] at one
    have z := E.kill (s i)
    rw [one] at z
    exact ⟨i,by simpa [mulN] using z⟩
  obtain ⟨u,v,eq⟩ := inverse (Nat.pos_of_ne_zero zero) E.pos hk
  apply C i k u
  rw [← mulN_mul,eq,mulN_add,mulN_mul _ E.N,E.kill,mulN_zero,add_zero]
  simp [mulN]

def Spectral (U : Table X G R) : Prop :=
  ∀ a b x, U.wave (a+b) x = U.wave a x * U.wave b x

variable [OfNat R 1] [Law R]

theorem table_period (U : Table X G R) (spectral : Spectral U)
    {m : Nat} (kill : ∀ y : G, mulN y m = 0) (x : X) : mulN x m = 0 := by
  have identity (a b d : R) (h : a*b = d) (idem : a*a = a)
      (absorb : a*d = a) : a = d := by
    calc
      a = a*d := absorb.symm
      _ = a*b := by rw [← h,← Law.assoc,idem]
      _ = d := h
  have origin (a : G) : U.wave a 0 = U.wave 0 x := by
    have h1 : U.wave a 0 = U.wave 0 0 :=
      identity _ (U.wave (-a) 0) _ (by rw [← spectral,add_neg])
        (by rw [U.char,Ab.zero_add]) (by rw [← spectral,add_zero])
    have h2 : U.wave 0 x = U.wave 0 0 :=
      identity _ (U.wave 0 (-x)) _ (by rw [U.char,add_neg])
        (by rw [← spectral,Ab.zero_add]) (by rw [U.char,add_zero])
    exact h1.trans h2.symm
  have cross (a : G) (n : Nat) : U.wave a (mulN x n) = U.wave (mulN a n) x := by
    induction n with
    | zero => exact origin a
    | succ n ih => rw [mulN,mulN,← U.char,spectral,ih]
  have eq : (fun a => U.wave a (mulN x m)) = (fun a => U.wave a 0) :=
    funext (fun a => by rw [cross,kill,origin])
  apply Classical.byContradiction
  intro nonzero
  have bad := U.orth_other _ nonzero
  rw [eq,U.orth_zero] at bad
  have impossible := U.scale_inj 0 1 (by rw [bad,mulN_zero,mulN_zero])
  omega

omit [Law R] in
theorem pairing_exists (T : System Z G R) (e : Encoding A R)
    (lift : ∀ y x, ∃ a, T.wave y x = e.val a)
    (sep : ∀ y, (∀ x, T.wave y x = 1) → y = 0) :
    ∃ B : Pairing Z G A, ∀ y x, T.wave y x = e.val (B.ev y x) := by
  let ev := fun y x => Classical.choose (lift y x)
  have eq (y x) : T.wave y x = e.val (ev y x) := Classical.choose_spec (lift y x)
  refine ⟨⟨ev,?_,?_,?_⟩,eq⟩
  · intro x y z
    apply enc_inj e
    rw [e.add,← eq,← eq,← eq,T.spectral]
  · intro x z w
    apply enc_inj e
    rw [e.add,← eq,← eq,← eq,T.spatial]
  · intro x h
    exact sep x (fun z => by rw [eq,h,e.zero])

theorem prepare (T : System Z G R) (e : Encoding A R) (roots : Roots A)
    (fin : FiniteList Z) (bound : RankBound Z r)
    (lift : ∀ y x, ∃ a, T.wave y x = e.val a)
    (sep : ∀ y, (∀ x, T.wave y x = 1) → y = 0) (s : I → G) :
    ∃ L : Axes G, ∃ gs : List G, gs.length ≤ r ∧ (∀ x, Combo gs x) ∧
      Nonempty (Blocks s r) ∧
      ∃ ps : List (L.P s), ps.length ≤ r ∧ ∀ x, Combo ps x := by
  obtain ⟨B,_⟩ := pairing_exists T e lift sep
  obtain ⟨E⟩ := common_period fin
  obtain ⟨gs,sz,span⟩ := B.generators E bound (cyclic_torsion e roots)
  obtain ⟨L,_⟩ := split_period (B.period E)
  exact ⟨L,gs,sz,span,blocks_exist L.E.pos L.E.kill sz span s,L.basis s sz span⟩

theorem recover_from_rank (T : System Z G R) {f g : Z → R}
    (rank : 2 ≤ r) (fin : FiniteList Z) (bound : RankBound Z r)
    (same : T.EqualData (2*r+2) f g)
    (e : Encoding A R) (roots : Roots A)
    (lift : ∀ y x, ∃ a, T.wave y x = e.val a)
    (sep : ∀ y, (∀ x, T.wave y x = 1) → y = 0)
    (support : ∀ i, T.ft f (s i) ≠ 0)
    (ratio : ∀ i, T.ft g (s i) = T.ft f (s i) * e.val (ρ i))
    (raw : UnitClosed s) :
    ∃ L : Axes G, ∃ δ : G → A, Global s ρ δ ∧
      ∃ χ : L.P s → Bool, IsSign χ ∧ (signed (L.data s) s ρ δ).Aligned χ ∧
        ∀ (Y : Type) [Ab Y] (U : Table Y (L.O s) R), Spectral U →
          SliceConclusion (signed (L.data s) s ρ δ) χ U := by
  obtain ⟨L,gs,_,span,⟨blocks⟩,ps,size,basis⟩ := prepare T e roots fin bound lift sep s
  have C := L.coordinates s
  have cl := L.closed s (orbit_of_closed raw L.E)
  have odd := L.odd
  obtain ⟨neg,cover⟩ := closed_pairs C cl (by omega) (L.kp s) (L.ko s)
  obtain ⟨δ,d,χ,hχ,al⟩ := from_counts T rank same e support ratio neg cover blocks
    L.E.pos L.E.kill span roots (unique_minus e) C cl size basis odd (L.kp s)
    (L.ko s) (L.gen s)
  exact ⟨L,δ,d,χ,hχ,al,fun _ _ U sp => slices al U odd (table_period U sp (L.ko s))⟩

end FiveSpots.Fourier.Gluing.Decomp

namespace FiveSpots.Fourier.Spectrum
open Gluing Gluing.Decomp

variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1]

def indicator (b : Z → Bool) (x : Z) : R := if b x then 1 else 0

def hit (b : Z → Bool) (x : Z) (ts : List Z) : Bool :=
  ts.all (fun t => b (x+t))

def count (sites : List Z) (b : Z → Bool) (ts : List Z) : Nat :=
  (sites.filter (fun x => hit b x ts)).length

def SameCounts (sites : List Z) (K : Nat) (b c : Z → Bool) : Prop :=
  ∀ ts : List Z, 1 ≤ ts.length → ts.length ≤ K → count sites b ts = count sites c ts

structure Conjugation (T : System Z G R) where
  bar : R → R
  zero : bar 0 = 0
  add : ∀ a b, bar (a+b) = bar a + bar b
  mul : ∀ a b, bar (a*b) = bar a * bar b
  invol : ∀ a, bar (bar a) = a
  one : bar 1 = 1
  wave : ∀ y x, bar (T.wave y x) = T.wave (-y) x

variable {T : System Z G R} {b c : Z → Bool} {K : Nat}

def Support (T : System Z G R) (b : Z → Bool) :=
  {y : G // T.ft (indicator b) y ≠ 0}

def freq (T : System Z G R) (b : Z → Bool) (i : Support T b) : G := i.val

theorem exact_support (y : G) :
    (∃ i : Support T b, freq T b i = y) ↔ T.ft (indicator b) y ≠ 0 := by
  constructor
  · rintro ⟨i,rfl⟩; exact i.property
  · exact fun h => ⟨⟨y,h⟩,rfl⟩

theorem empty_case {sites : List Z} (nonempty : sites ≠ [])
    (one : 1 ≤ K) (same : SameCounts sites K b c) (empty : ∀ x, b x = false) :
    b = c := by
  cases sites with
  | nil => contradiction
  | cons z zs =>
    funext x
    let t := -z+x
    have offset : z+t = x := by unfold t;rw [← Ab.assoc,add_neg,Ab.zero_add]
    have eq := same [t] (by simp) one
    have zero : count (z::zs) b [t] = 0 := by simp [count,hit,empty]
    rw [zero] at eq
    rw [empty]
    cases hz : c x with
    | false => rfl
    | true => simp [count,hit,offset,hz] at eq

variable [Law R]

theorem hit_readings (b : Z → Bool) (x : Z) (ts : List Z) :
    readings (indicator b) x ts = (if hit b x ts then (1 : R) else 0) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change indicator b (x+t) * readings (indicator b) x ts = _
    rw [ih]
    cases h : b (x+t) <;> simp [indicator,hit,h,mul_zero_left,Law.one]

theorem integer_count (T : System Z G R) (b : Z → Bool) (ts : List Z) :
    T.deck (indicator b) ts = mulN (1 : R) (count T.sites b ts) := by
  unfold System.deck count
  induction T.sites with
  | nil => rfl
  | cons x xs ih =>
    rw [total,hit_readings,ih]
    cases h : hit b x ts <;> simp [h,mulN,Ab.comm]

theorem to_decks (T : System Z G R) (same : SameCounts T.sites K b c) :
    T.EqualData K (indicator b) (indicator c) := by
  intro ts lo hi
  rw [integer_count,integer_count,same ts lo hi]

omit [Law R] in
theorem one_ne (T : System Z G R) : (1 : R) ≠ 0 := by
  intro bad
  apply T.positive_size
  simp only [bad,total_zero]

theorem occupied (T : System Z G R) (b : Z → Bool) (y : G) :
    T.ft (indicator b) y = total (T.wave y) (T.sites.filter b) := by
  unfold System.ft
  induction T.sites with
  | nil => rfl
  | cons x xs ih =>
    rw [total,ih]
    cases h : b x <;> simp [indicator,h,total,Law.one,mul_zero_left]

theorem reflected (C : Conjugation T) (b : Z → Bool) (y : G) :
    C.bar (T.ft (indicator b) y) = T.ft (indicator b) (-y) := by
  rw [occupied,occupied]
  induction T.sites.filter b with
  | nil => exact C.zero
  | cons x xs ih => rw [total,total,C.add,C.wave,ih]

def normSq (C : Conjugation T) (x : R) := x * C.bar x

def PairsEqual (sites : List Z) (b c : Z → Bool) :=
  ∀ x y, count sites b [x,y] = count sites c [x,y]

theorem pairs_of_counts {sites : List Z} (same : SameCounts sites K b c) (two : 2 ≤ K) :
    PairsEqual sites b c := fun x y => same [x,y] (by simp) two

theorem pair_decks (T : System Z G R) (same : PairsEqual T.sites b c) :
    T.EqualData 2 (indicator b) (indicator c) := by
  apply to_decks
  intro ts lo hi
  match ts with
  | [] => simp at lo
  | [x] =>
    have h := same x x
    simpa [count,hit] using h
  | [x,y] => exact same x y
  | x::y::z::zs => simp at hi

theorem equal_squares (C : Conjugation T) (same : PairsEqual T.sites b c) (y : G) :
    normSq C (T.ft (indicator b) y) = normSq C (T.ft (indicator c) y) := by
  have h := T.zero_sum_products (pair_decks T same) (fun z : G => z)
    [y,-y] (Nat.le_refl _) (by simp [total])
  rw [normSq,normSq,reflected,reflected]
  simpa only [prod,System.right_one] using h

theorem square_zero (C : Conjugation T) (z : R) : normSq C z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_cases zero : z = 0
    · exact zero
    have van : C.bar z = 0 :=
      Law.cancel zero (h.trans (by rw [Coeff.mul_comm,mul_zero_left]))
    exact (C.invol z).symm.trans ((congrArg C.bar van).trans C.zero)
  · intro h;rw [normSq,h,mul_zero_left]

theorem common_support (C : Conjugation T) (same : PairsEqual T.sites b c) (y : G) :
    T.ft (indicator b) y ≠ 0 ↔ T.ft (indicator c) y ≠ 0 := by
  rw [Ne,Ne,← square_zero C,← square_zero C (T.ft (indicator c) y),equal_squares C same]

end FiveSpots.Fourier.Spectrum

namespace FiveSpots.Fourier.Spectrum
open Gluing Gluing.Decomp
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1]
variable {T : System Z G R} {b c : Z → Bool} {K : Nat}

def Division (R : Type) [Coeff R] : Prop :=
  ∀ a b : R, a ≠ 0 → ∃ q, a*q = b

def UnitRoots (C : Conjugation T) : Prop :=
  ∀ m : Nat, 0 < m → ∀ a : R, normSq C a = 1 →
    ∃ z : R, normSq C z = 1 ∧ power z m = a

structure Circle (C : Conjugation T) where
  val : R
  norm : normSq C val = 1

theorem Circle.ext {C : Conjugation T} {x y : Circle C} (h : x.val = y.val) : x = y := by
  cases x;cases y;congr

variable [Law R]
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

theorem norm_mul (C : Conjugation T) (x y : R) :
    normSq C (x*y) = normSq C x * normSq C y := by
  unfold normSq
  rw [C.mul]
  ac_rfl

instance (C : Conjugation T) : Ab (Circle C) where
  zero := ⟨1,by rw [normSq,C.one,Law.one]⟩
  add x y := ⟨x.val*y.val,by rw [norm_mul,x.norm,y.norm,Law.one]⟩
  neg x := ⟨C.bar x.val,by rw [normSq,C.invol,Coeff.mul_comm];exact x.norm⟩
  assoc x y z := Circle.ext (Law.assoc x.val y.val z.val)
  comm x y := Circle.ext (Coeff.mul_comm x.val y.val)
  zero_add x := Circle.ext (Law.one x.val)
  neg_add x := Circle.ext ((Coeff.mul_comm _ _).trans x.norm)

def encoding (C : Conjugation T) : Encoding (Circle C) R where
  val := Circle.val
  zero := rfl
  add _ _ := rfl
  faithful _ h := Circle.ext h

theorem circle_roots (C : Conjugation T) (roots : UnitRoots C) : Roots (Circle C) := by
  intro m pos a
  obtain ⟨z,n,h⟩ := roots m pos a.val a.norm
  let q : Circle C := ⟨z,n⟩
  exact ⟨q,Circle.ext ((power_enc (encoding C) q m).trans h)⟩

theorem lift_wave (C : Conjugation T) (y : G) (x : Z) :
    ∃ a, T.wave y x = (encoding C).val a := by
  have h : normSq C (T.wave y x) = 1 := by
    rw [normSq,C.wave,← T.spectral,add_neg,T.trivial]
  exact ⟨⟨_,h⟩,rfl⟩

theorem phase_quotient (C : Conjugation T) (div : Division R)
    (same : PairsEqual T.sites b c) (i : Support T b) :
    ∃ q : Circle C, T.ft (indicator c) (freq T b i) =
      T.ft (indicator b) (freq T b i) * q.val := by
  let x := T.ft (indicator b) (freq T b i)
  let y := T.ft (indicator c) (freq T b i)
  have nonzero : x ≠ 0 := i.property
  obtain ⟨z,hz⟩ := div x y nonzero
  have nz : normSq C x ≠ 0 := fun h => nonzero ((square_zero C x).mp h)
  have mag : normSq C x = normSq C y := equal_squares C same _
  have good : normSq C z = 1 := by
    apply Law.cancel nz
    rw [← norm_mul,hz,System.right_one,mag]
  exact ⟨⟨z,good⟩,hz.symm⟩

def Ratios (C : Conjugation T) (b c : Z → Bool) (ρ : Support T b → Circle C) : Prop :=
  ∀ i, T.ft (indicator c) (freq T b i) =
      T.ft (indicator b) (freq T b i) * (encoding C).val (ρ i)

theorem unique_ratios (C : Conjugation T) (div : Division R)
    (same : PairsEqual T.sites b c) :
    ∃ ρ : Support T b → Circle C, Ratios C b c ρ ∧
      ∀ σ, Ratios C b c σ → σ = ρ := by
  let ρ (i : Support T b) := Classical.choose (phase_quotient C div same i)
  have ok : Ratios C b c ρ := fun i => Classical.choose_spec (phase_quotient C div same i)
  refine ⟨ρ,ok,?_⟩
  intro σ h
  funext i
  exact Circle.ext (Law.cancel i.property ((h i).symm.trans (ok i)))

theorem full_relations (C : Conjugation T) (div : Division R)
    (two : 2 ≤ K) (same : SameCounts T.sites K b c) :
    ∃ ρ : Support T b → Circle C, Ratios C b c ρ ∧ Relations K (freq T b) ρ := by
  obtain ⟨ρ,h,_⟩ := unique_ratios C div (pairs_of_counts same two)
  exact ⟨ρ,h,T.phase_relations (to_decks T same) (freq T b) ρ (encoding C)
    (fun i => i.property) h⟩

end FiveSpots.Fourier.Spectrum

namespace FiveSpots.Fourier.Spectrum
open Gluing Gluing.Decomp
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1]
variable {T : System Z G R} {b c : Z → Bool}

def CyclotomicAction (R : Type) [Coeff R] [OfNat R 1] : Prop :=
  ∀ n k : Nat, 0 < n → Nat.Coprime k n →
    ∃ σ : R → R, σ 0 = 0 ∧ (∀ u v, σ (u+v) = σ u + σ v) ∧
      ∀ z : R, power z n = 1 → σ z = power z k

theorem wave_power (T : System Z G R) (y : G) (x : Z) (k : Nat) :
    T.wave (mulN y k) x = power (T.wave y x) k := by
  induction k with
  | zero => exact T.trivial x
  | succ k ih => rw [mulN,T.spectral,ih,power,Coeff.mul_comm]

theorem reverse_period {y : G} {k a : Nat} (rev : mulN (mulN y k) a = y) :
    y = 0 ∨ k = 1 ∨ ∃ n, 0 < n ∧ Nat.Coprime a n ∧ mulN (mulN y k) n = 0 := by
  rw [← mulN_mul] at rev
  by_cases small : k*a = 0
  · rw [small,mulN] at rev
    exact Or.inl rev.symm
  by_cases single : k*a = 1
  · have dv : k ∣ 1 := single ▸ Nat.dvd_mul_right k a
    exact Or.inr (Or.inl (Nat.eq_one_of_dvd_one dv))
  have pos : 0 < k*a := by omega
  have ann : mulN y (k*a-1) = 0 := by
    have eq : mulN y (k*a-1) + y = y := by
      change mulN y (k*a-1+1) = y
      rwa [Nat.sub_add_cancel pos]
    calc
      _ = mulN y (k*a-1) + (y + -y) := by simp
      _ = 0 := by rw [← Ab.assoc,eq,add_neg]
  exact Or.inr (Or.inr ⟨k*a-1,by omega,
    Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left a k) (negative_unit pos).symm,
    scale_annihilator y k ann⟩)

variable [Law R]

theorem send_zero (T : System Z G R) (act : CyclotomicAction R)
    (b : Z → Bool) {y : G} {n k : Nat} (pos : 0 < n)
    (unit : Nat.Coprime k n) (ann : mulN y n = 0)
    (zero : T.ft (indicator b) y = 0) :
    T.ft (indicator b) (mulN y k) = 0 := by
  obtain ⟨σ,origin,add,on_roots⟩ := act n k pos unit
  have point (x : Z) : σ (T.wave y x) = T.wave (mulN y k) x := by
    rw [wave_power,on_roots _ (by rw [← wave_power,ann,T.trivial])]
  have transport (xs : List Z) :
      σ (total (T.wave y) xs) = total (T.wave (mulN y k)) xs := by
    induction xs with
    | nil => exact origin
    | cons x xs ih => rw [total,total,add,point,ih]
  rw [occupied] at zero
  rw [occupied,← transport,zero,origin]

theorem unit_closed (T : System Z G R) (act : CyclotomicAction R) (b : Z → Bool) :
    UnitClosed (freq T b) := by
  intro i k a rev
  have nz : T.ft (indicator b) (mulN (freq T b i) k) ≠ 0 := by
    rcases reverse_period rev with z | id | ⟨n,pos,co,ann⟩
    · rw [z,mulN_zero,← z]; exact i.property
    · rw [id,mulN,mulN,Ab.zero_add];exact i.property
    · intro bad
      have h := send_zero T act b pos co ann bad
      rw [rev] at h
      exact i.property h
  exact ⟨⟨_,nz⟩,rfl⟩

theorem recover_binary {r : Nat} (T : System Z G R)
    (rank : 2 ≤ r) (fin : FiniteList Z) (bound : RankBound Z r)
    (same : SameCounts T.sites (2*r+2) b c)
    (C : Conjugation T) (div : Division R) (roots : UnitRoots C)
    (act : CyclotomicAction R) (sep : ∀ y, (∀ x, T.wave y x = 1) → y = 0) :
    (∀ y, T.ft (indicator b) y ≠ 0 ↔ T.ft (indicator c) y ≠ 0) ∧
    ∃ ρ : Support T b → Circle C, Ratios C b c ρ ∧
      ∃ L : Axes G, ∃ δ : G → Circle C, Global (freq T b) ρ δ ∧
        ∃ χ : L.P (freq T b) → Bool, IsSign χ ∧
          (signed (L.data (freq T b)) (freq T b) ρ δ).Aligned χ ∧
          ∀ (Y : Type) [Ab Y] (U : Table Y (L.O (freq T b)) R), Spectral U →
            SliceConclusion (signed (L.data (freq T b)) (freq T b) ρ δ) χ U := by
  have pair := pairs_of_counts same (by omega)
  obtain ⟨ρ,ratio,_⟩ := unique_ratios C div pair
  exact ⟨common_support C pair,ρ,ratio,
    recover_from_rank T rank fin bound (to_decks T same) (encoding C) (circle_roots C roots)
      (lift_wave C) sep (fun i => i.property) ratio (unit_closed T act b)⟩

end FiveSpots.Fourier.Spectrum

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum

variable {I J Z G R : Type}

structure Listing (I : Type) where
  elems : List I
  nd : elems.Nodup
  all : ∀ i, i ∈ elems

theorem listing_exists (fin : FiniteList I) : Nonempty (Listing I) := by
  have aux (l : List I) : ∃ t : List I, t.Nodup ∧ ∀ i, i ∈ l → i ∈ t := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons i l ih =>
      obtain ⟨t,nd,h⟩ := ih
      by_cases known : i ∈ t
      · refine ⟨t,nd,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact known
        · exact h j m
      · refine ⟨i::t,List.nodup_cons.mpr ⟨known,nd⟩,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h j m)
  obtain ⟨l,cover⟩ := fin
  obtain ⟨t,nd,h⟩ := aux l
  exact ⟨⟨t,nd,fun i => h i (cover i)⟩⟩

theorem filter_nd (l : List I) (nd : l.Nodup) (f : I → Bool) : (l.filter f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    cases h : f x with
    | false => simpa [h] using ih tail
    | true =>
      simp only [List.filter_cons,h,ite_true]
      exact List.nodup_cons.mpr ⟨fun mem => out (List.mem_filter.mp mem).1,ih tail⟩

theorem total_perm {B : Type} [Ab B] (f : I → B) {l v : List I} (eq : l.Perm v) :
    total f l = total f v := by
  induction eq with
  | nil => rfl
  | cons i _ ih => rw [total,total,ih]
  | swap x y t => simp only [total];ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

theorem total_map {B : Type} [Ab B] (f : I → J) (g : J → B) (l : List I) :
    total g (l.map f) = total (fun i => g (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,total,ih]

theorem exchange_sum {B : Type} [Ab B] (f : I → J → B) (us : List I) (vs : List J) :
    total (fun u => total (f u) vs) us =
      total (fun v => total (fun u => f u v) us) vs := by
  induction us with
  | nil => simp only [total,total_zero]
  | cons u us ih => simp only [total,ih,total_add]

theorem total_constant {B : Type} [Ab B] (l : List I) (a : B) :
    total (fun _ => a) l = mulN a l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [total,ih,List.length_cons,mulN,Ab.comm]

theorem at_one {B : Type} [Ab B] (L : Listing I) (i : I) (f : I → B)
    (h : ∀ j, j ≠ i → f j = 0) : total f L.elems = f i := by
  have gone (l : List I) (no : i ∉ l) : total f l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mem_cons,not_or] at no
      rw [total,h a (Ne.symm no.1),ih no.2,Ab.zero_add]
  have aux (l : List I) (nd : l.Nodup) (present : i ∈ l) : total f l = f i := by
    induction l with
    | nil => simp at present
    | cons a l ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp present with rfl|here
      · rw [total,gone l out,add_zero]
      · have ne : a ≠ i := fun e => out (e.symm ▸ here)
        rw [total,h _ ne,Ab.zero_add,ih tail here]
  exact aux _ L.nd (L.all i)

theorem Listing.translate {B : Type} [Ab B] [Ab I] (L : Listing I) (u : I)
    (f : I → B) : total (fun t => f (u+t)) L.elems = total f L.elems := by
  have inj (a b : I) (h : u+a = u+b) : a=b := by
    have eq := congrArg (fun y => -u+y) h
    simpa only [← Ab.assoc,Ab.neg_add,Ab.zero_add] using eq
  have nd (l : List I) (hl : l.Nodup) : (l.map (fun t => u+t)).Nodup := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp hl
      refine List.nodup_cons.mpr ⟨?_,ih tail⟩
      intro member
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp member
      exact out ((inj x a eq) ▸ hx)
  rw [← total_map (fun t => u+t)]
  apply total_perm
  apply (List.perm_ext_iff_of_nodup (nd _ L.nd) L.nd).mpr
  exact fun x => ⟨fun _ => L.all x,fun _ =>
    List.mem_map.mpr ⟨-u+x,L.all _,by rw [← Ab.assoc,add_neg,Ab.zero_add]⟩⟩

variable [Ab G]

theorem finite_span (E : Period G) {gs : List G} (span : ∀ x, Combo gs x) :
    FiniteList G := by
  have aux (l : List G) : ∃ t : List G, ∀ y, Combo l y → y ∈ t := by
    induction l with
    | nil =>
      refine ⟨[0],?_⟩
      intro y h
      exact List.mem_singleton.mpr h
    | cons a l ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨(List.range E.N).flatMap (fun n => t.map (fun z => mulN a n + z)),?_⟩
      rintro _ ⟨n,z,hz,rfl⟩
      have red : mulN a (n%E.N) = mulN a n := by
        calc
          _ = mulN a (n%E.N + E.N*(n/E.N)) := by
            rw [mulN_add,mulN_mul a E.N,E.kill,mulN_zero,add_zero]
          _ = _ := by rw [Nat.mod_add_div]
      exact List.mem_flatMap.mpr ⟨n%E.N,List.mem_range.mpr (Nat.mod_lt n E.pos),
        List.mem_map.mpr ⟨z,ht z hz,by rw [red]⟩⟩
  obtain ⟨l,hl⟩ := aux gs
  exact ⟨l,fun x => hl x (span x)⟩

variable [Coeff R] [OfNat R 1]

def CharZero (R : Type) [Coeff R] [OfNat R 1] : Prop :=
  ∀ m n : Nat, mulN (1 : R) m = mulN (1 : R) n → m = n

variable [Law R]

theorem vanishes (L : Listing G) (w : G → R) (mult : ∀ x y, w (x+y) = w x * w y)
    (u : G) (nontriv : w u ≠ 1) : total w L.elems = 0 := by
  by_cases h : total w L.elems = 0
  · exact h
  have eq := L.translate u w
  simp only [mult,← total_mul] at eq
  apply False.elim
  apply nontriv
  apply Law.cancel h
  rw [Coeff.mul_comm,eq,System.right_one]

omit [Law R] in
theorem Listing.scale_inj (L : Listing G) (char : CharZero R) :
    ∀ m n : Nat, mulN (total (fun _ => (1 : R)) L.elems) m =
      mulN (total (fun _ => (1 : R)) L.elems) n → m = n := by
  intro m n eq
  rw [total_constant,← mulN_mul,← mulN_mul] at eq
  have pos : 0 < L.elems.length := List.length_pos_of_mem (L.all 0)
  exact Nat.eq_of_mul_eq_mul_left pos (char _ _ eq)

end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1]
variable {T : System Z G R}

structure Frame (T : System Z G R) where
  nd : T.sites.Nodup
  cover : ∀ x, x ∈ T.sites
  F : Listing G
  char : CharZero R
  spatial : ∀ x, (∀ y, T.wave y x = 1) → x = 0
  spectral : ∀ y, (∀ x, T.wave y x = 1) → y = 0

namespace Frame
variable (B : Frame T) [Law R]
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

def sites := (⟨T.sites,B.nd,B.cover⟩ : Listing Z)
def scale : R := total (fun _ => 1) B.F.elems

omit [Law R] in
theorem scale_ne : B.scale ≠ 0 := by
  intro h
  have bad := B.F.scale_inj B.char 0 1 (by rw [show total (fun _ => (1 : R)) B.F.elems = 0 from h,
    mulN_zero,mulN_zero])
  omega

theorem wave_origin (T : System Z G R) (y : G) : T.wave y 0 = 1 := by
  have w : T.wave y (0:Z) * T.wave (-y) 0 = 1 := by rw [← T.spectral,add_neg,T.trivial]
  calc
    _ = T.wave y 0 * 1 := (System.right_one _).symm
    _ = 1 := by rw [← w,← Law.assoc,← T.spatial,Ab.zero_add]

include B in
theorem orthogonal {x : Z} (ne : x ≠ 0) : total (fun y => T.wave y x) B.F.elems = 0 := by
  obtain ⟨y,hy⟩ := Classical.not_forall.mp (fun all => ne (B.spatial _ all))
  exact vanishes B.F (fun t => T.wave t x) (fun a b => T.spectral a b x) y hy

include B in
theorem orthogonal_sites {y : G} (ne : y ≠ 0) : total (T.wave y) T.sites = 0 := by
  obtain ⟨x,hx⟩ := Classical.not_forall.mp (fun all => ne (B.spectral _ all))
  exact vanishes B.sites (T.wave y) (T.spatial y) x hx

theorem inverse_sum (f : Z → R) (z : Z) :
    total (fun y => T.wave y (-z) * T.ft f y) B.F.elems = f z * B.scale := by
  have expand (y : G) : T.wave y (-z) * T.ft f y =
      total (fun x => f x * T.wave y (x + -z)) T.sites := by
    rw [System.ft,total_mul]
    apply congrArg (fun g => total g T.sites)
    funext x
    rw [T.spatial]
    ac_rfl
  simp only [expand]
  rw [exchange_sum (fun y x => f x * T.wave y (x + -z))]
  have eq (x : Z) : total (fun y => f x * T.wave y (x + -z)) B.F.elems =
      f x * total (fun y => T.wave y (x + -z)) B.F.elems :=
    (total_mul _ (fun y => T.wave y (x + -z)) _).symm
  simp only [eq]
  let g : Z → R := fun x => f x * total (fun y => T.wave y (x + -z)) B.F.elems
  have vanish (x : Z) (ne : x ≠ z) : g x = 0 := by
    unfold g
    rw [B.orthogonal (fun h => ne (add_eq_zero h)),Coeff.mul_comm,mul_zero_left]
  change total g B.sites.elems = _
  rw [at_one B.sites z g vanish]
  simp only [g,add_neg,wave_origin,scale]

include B in
theorem inject {f g : Z → R} (eq : ∀ y, T.ft f y = T.ft g y) : f = g := by
  funext z
  apply Law.cancel B.scale_ne
  rw [Coeff.mul_comm,← B.inverse_sum,Coeff.mul_comm B.scale,← B.inverse_sum]
  simp only [eq]

include B in

theorem realize (d : G → R) (one : d 0 = 1)
    (mul : ∀ u v, d (u+v) = d u * d v) :
    ∃ t : Z, ∀ y, T.wave y t = d y := by
  let W (x : Z) (y : G) := d y * T.wave y x
  have inner : total (fun y => total (fun x => W x y) T.sites) B.F.elems =
      total (fun _ => (1 : R)) T.sites := by
    have zero (y : G) (ne : y ≠ 0) : total (fun x => W x y) T.sites = 0 := by
      unfold W
      rw [← total_mul _ (T.wave y),B.orthogonal_sites ne,Coeff.mul_comm,mul_zero_left]
    rw [at_one B.F 0 _ zero]
    simp only [W,one,T.trivial,Law.one]
  apply Classical.byContradiction
  intro no
  have outer (x : Z) : total (W x) B.F.elems = 0 := by
    have non : ¬ ∀ y, W x y = 1 := by
      intro flat
      apply no
      refine ⟨-x,fun y => ?_⟩
      calc
        _ = (d y * T.wave y x) * T.wave y (-x) := by
          change _ = W x y * _
          rw [flat,Law.one]
        _ = d y := by rw [Law.assoc,← T.spatial,add_neg,wave_origin,System.right_one]
    obtain ⟨y,hy⟩ := Classical.not_forall.mp non
    apply vanishes B.F (W x) _ y hy
    intro u v
    unfold W
    rw [mul,T.spectral];ac_rfl
  have eq := exchange_sum W T.sites B.F.elems
  rw [inner] at eq
  simp only [outer,total_zero] at eq
  exact T.positive_size eq.symm

end Frame
end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum

variable {Z G R I : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {C : Conjugation T}

def pm (C : Conjugation T) (b : Bool) : Circle C :=
  if b then ⟨-1,by
    rw [normSq,linear_neg C.bar C.add,C.one,square_neg,Law.one]⟩ else 0

theorem pm_add (C : Conjugation T) (b d : Bool) :
    pm C (b ^^ d) = pm C b + pm C d := by
  cases b <;> cases d
  · exact (Ab.zero_add 0).symm
  · exact (Ab.zero_add _).symm
  · exact (add_zero _).symm
  · apply Circle.ext
    change (1 : R) = (-1)*(-1)
    rw [square_neg,Law.one]

theorem pm_neg (C : Conjugation T) (b : Bool) : -(pm C b) = pm C b := by
  apply Eq.symm
  apply neg_unique
  rw [← pm_add,Bool.xor_self]
  rfl

theorem pm_read (char : CharZero R) (a : Circle C) (h : dbl a = 0) :
    pm C (signBit a) = a := by
  by_cases zero : a = 0
  · rw [zero,signBit_zero];rfl
  have ne : pm C true ≠ 0 := by
    intro same
    have mixed : -(1 : R) = 1 := congrArg Circle.val same
    have bad : mulN (1 : R) 2 = mulN (1 : R) 0 := by
      have z := add_neg (1 : R)
      rw [mixed] at z
      simpa [mulN] using z
    have := char _ _ bad
    omega
  have two : dbl (pm C true) = 0 := by rw [dbl,← pm_add];rfl
  have read : signBit a = true := by simp [signBit,zero]
  rw [read]
  exact unique_minus (encoding C) _ _ two h ne zero

theorem extend_sign (B : Frame T) (roots : UnitRoots C)
    (s : I → G) (L : Axes G) (χ : L.P s → Bool) (sg : IsSign χ) :
    ∃ σ : G → Circle C, σ 0 = 0 ∧ (∀ a b, σ (a+b) = σ a + σ b) ∧
      ∀ i, σ (s i) = pm C (χ ((L.data s).p i)) := by
  let H (x : G) (y : Circle C) := ∃ p : L.P s, p.val = x ∧ pm C (χ p) = y
  have ok : Partial H := by
    refine ⟨⟨0,rfl,by rw [sg.1];rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
      exact ⟨p+q,rfl,by rw [sg.2,pm_add]⟩
    · rintro _ ⟨p,eq,rfl⟩
      have z : p = 0 := FiveSpots.Fourier.Gluing.Decomp.Part.ext eq
      rw [z,sg.1];rfl
  have span (x : G) : Combo B.F.elems x := mem_combo (B.F.all x)
  obtain ⟨w,zero,add,agrees⟩ := ok.extend L.E.pos L.E.kill (circle_roots C roots) span
  exact ⟨fun y => w (mulN y L.u),by simp only [mulN_zero,zero],
    fun a b => by simp only [mulN_sum,add],
    fun i => agrees _ _ ⟨(L.data s).p i,rfl,rfl⟩⟩

def moved (b : Z → Bool) (t x : Z) := b (t+x)

theorem ft_moved (T : System Z G R) (b : Z → Bool) (t : Z) (y : G) :
    T.ft (indicator (moved b t)) y = T.wave y (-t) * T.ft (indicator b) y := by
  rw [← T.shift,System.ft]
  apply congrArg (fun h => total h T.sites)
  funext x
  exact Coeff.mul_comm _ _

theorem flip_mul (b : Bool) (a : R) :
    a * (pm C b).val = flip b a := by
  cases b
  · exact System.right_one _
  · change a * (-1) = -a
    rw [Coeff.mul_comm,neg_mul,Law.one]

local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

variable {b c : Z → Bool} {ρ : Support T b → Circle C} {δ : G → Circle C}

theorem shift_supported (B : Frame T) (roots : UnitRoots C)
    (ratio : Ratios C b c ρ) (glob : Global (freq T b) ρ δ)
    (L : Axes G) (χ : L.P (freq T b) → Bool) (sg : IsSign χ) :
    ∃ t : Z, ∀ i : Support T b,
      T.ft (indicator (moved c t)) (freq T b i) =
      flip (signBit (ρ i + -δ (freq T b i)) ^^ χ ((L.data (freq T b)).p i))
        (T.ft (indicator b) (freq T b i)) := by
  obtain ⟨σ,z,add,ext⟩ := extend_sign B roots (freq T b) L χ sg
  let d (y : G) := δ y + σ y
  have dh (x y : G) : d (x+y) = d x + d y := by
    unfold d;rw [glob.2.1,add];ac_rfl
  have dz : (d 0).val = 1 := by unfold d;rw [glob.1,z,Ab.zero_add];rfl
  obtain ⟨t,ht⟩ := B.realize (fun y => (d y).val) dz
    (fun u v => by rw [dh];rfl)
  refine ⟨t,?_⟩
  intro i
  have phase : dbl (ρ i + -δ (freq T b i)) = 0 :=
    (glob.shift (unique_minus (encoding C)) (L.data (freq T b))).is_sign i
  have eq : ρ i + -d (freq T b i) =
      pm C (signBit (ρ i + -δ (freq T b i)) ^^ χ ((L.data (freq T b)).p i)) := by
    unfold d
    rw [pm_add,pm_read B.char _ phase,neg_sum,ext,pm_neg,Ab.assoc]
  have adj (y : G) : T.wave y (-t) = (-d y).val := by
    have eq1 : T.wave y (-t) * T.wave y t = 1 := by
      rw [← T.spatial,Ab.neg_add,Frame.wave_origin]
    have eq2 : (-d y).val * T.wave y t = 1 := by
      rw [ht]
      change (-d y + d y).val = 1
      rw [Ab.neg_add];rfl
    have nz : T.wave y t ≠ 0 := by
      intro h
      rw [h,Coeff.mul_comm,mul_zero_left] at eq1
      exact one_ne T eq1.symm
    apply Law.cancel nz
    rw [Coeff.mul_comm,eq1,Coeff.mul_comm,eq2]
  rw [ft_moved,ratio i,adj,← flip_mul (C := C),← eq]
  change _ = T.ft (indicator b) (freq T b i) * ((ρ i).val * (-d (freq T b i)).val)
  ac_rfl

def ByFiber (T : System Z G R) (v : Nat) (b c : Z → Bool) : Prop :=
  ∀ y : G, ∃ bit : Bool, ∀ a : G, mulN a v = mulN y v →
    T.ft (indicator c) a = flip bit (T.ft (indicator b) a)

theorem align (B : Frame T) (roots : UnitRoots C)
    (common : ∀ y, T.ft (indicator b) y ≠ 0 ↔ T.ft (indicator c) y ≠ 0)
    (ratio : Ratios C b c ρ) (glob : Global (freq T b) ρ δ)
    (L : Axes G) (χ : L.P (freq T b) → Bool) (sg : IsSign χ)
    (aligned : (signed (L.data (freq T b)) (freq T b) ρ δ).Aligned χ) :
    ∃ t, ByFiber T L.v b (moved c t) := by
  obtain ⟨t,act⟩ := shift_supported B roots ratio glob L χ sg
  let D := signed (L.data (freq T b)) (freq T b) ρ δ
  refine ⟨t,?_⟩
  intro y
  have const : ∃ bit : Bool, ∀ i, mulN (freq T b i) L.v = mulN y L.v →
      (D.bit i ^^ χ (D.p i)) = bit := by
    by_cases some : ∃ j, mulN (freq T b j) L.v = mulN y L.v
    · obtain ⟨j,hj⟩ := some
      exact ⟨_,fun i hi => aligned i j (FiveSpots.Fourier.Gluing.Decomp.Part.ext (hi.trans hj.symm))⟩
    · exact ⟨false,fun i hi => False.elim (some ⟨i,hi⟩)⟩
  obtain ⟨bit,hbit⟩ := const
  refine ⟨bit,?_⟩
  intro a same
  by_cases zero : T.ft (indicator b) a = 0
  · have other : T.ft (indicator c) a = 0 :=
      Classical.byContradiction (fun nz => (common a).mpr nz zero)
    rw [ft_moved,other,Coeff.mul_comm,mul_zero_left,zero]
    have neg0 : -(0 : R) = 0 := (neg_unique (Ab.zero_add _)).symm
    cases bit <;> simp [flip,neg0]
  · let i : Support T b := ⟨a,zero⟩
    rw [← hbit i same]
    exact act i

end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {E : Period Z} {v : Nat}

abbrev Slice (E : Period Z) (v : Nat) := Part E (fun z : Z => mulN z v)

theorem slice_listing (E : Period Z) (v : Nat) (fin : FiniteList Z) :
    Nonempty (Listing (Slice E v)) := by
  obtain ⟨l,cover⟩ := fin
  apply listing_exists
  let u := fun z : Z => mulN z v
  refine ⟨l.map (Part.item E u),?_⟩
  intro w
  obtain ⟨xs,hxs⟩ := w.member
  exact List.mem_map.mpr ⟨total id xs,cover _,FiveSpots.Fourier.Gluing.Decomp.Part.ext (by
    change mulN (total id xs) v = w.val
    rw [← total_scale];exact hxs)⟩

theorem transpose (T : System Z G R) (a : G) (x : Z) (m : Nat) :
    T.wave (mulN a m) x = T.wave a (mulN x m) := by
  induction m with
  | zero => exact (T.trivial x).trans (Frame.wave_origin T a).symm
  | succ n ih => rw [mulN,mulN,T.spectral,ih,T.spatial]

theorem minus_wave (T : System Z G R) (a : G) (x : Z) :
    T.wave (-a) x = T.wave a (-x) := by
  calc
    _ = T.wave (-a) x * (T.wave a x * T.wave a (-x)) := by
      rw [← T.spatial,add_neg,Frame.wave_origin,System.right_one]
    _ = _ := by rw [← Law.assoc,← T.spectral,Ab.neg_add,T.trivial,Law.one]

theorem odd_slice (B : Frame T) (L : Axes G) (w : Slice E L.v) :
    mulN w L.M = 0 := by
  apply Part.kill _ w
  intro z
  apply B.spatial
  intro y
  rw [← transpose,← transpose,← mulN_mul,Nat.mul_comm L.M L.v,
    mulN_mul,L.right,T.trivial]

def sliceTable (B : Frame T) (E : Period Z) (v : Nat) : Table (Slice E v) G R where
  keys := B.F.elems
  wave y w := T.wave y w.val
  scale := B.scale
  scale_inj := B.F.scale_inj B.char
  char y w u := (T.spatial y w.val u.val).symm
  orth_zero := by
    change total (fun y => T.wave y 0) _ = _
    simp only [Frame.wave_origin,Frame.scale]
  orth_other w h := B.orthogonal (fun eq => h (FiveSpots.Fourier.Gluing.Decomp.Part.ext eq))

variable (T : System Z G R) (W : Listing (Slice E v))

def restriction (b : Z → Bool) (y : G) (z : Z) : R :=
  total (fun w => T.wave y w.val * indicator b (w.val+z)) W.elems

def kernelSum (y a : G) : R :=
  total (fun w => T.wave (y + -a) w.val) W.elems

def occupiedRow (W : Listing (Slice E v)) (b : Z → Bool) (z : Z) :=
  W.elems.filter (fun w => b (w.val+z))

local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

theorem restriction_sum (B : Frame T) (b : Z → Bool) (y : G) (z : Z) :
    restriction T W b y z = (sliceTable B E v).spectrum (occupiedRow W b z) y := by
  unfold restriction Table.spectrum occupiedRow
  change _ = total (fun w : Slice E v => T.wave y w.val) _
  induction W.elems with
  | nil => rfl
  | cons w l ih =>
    rw [total,ih]
    cases h : b (w.val+z)
    · simp only [indicator,h,Bool.false_eq_true,ite_false,List.filter_cons]
      rw [Coeff.mul_comm,mul_zero_left,Ab.zero_add]
    · simp [indicator,h,total,System.right_one]

theorem restriction_ft (b : Z → Bool) (y a : G) :
    T.ft (restriction T W b y) a = T.ft (indicator b) a * kernelSum T W y a := by
  let body (z : Z) (w : Slice E v) :=
    T.wave y w.val * (T.wave a z * indicator b (w.val+z))
  have expand (z : Z) :
      restriction T W b y z * T.wave a z = total (body z) W.elems := by
    rw [Coeff.mul_comm,restriction,total_mul]
    apply congrArg (fun h => total h W.elems)
    funext w;unfold body;ac_rfl
  have swap (w : Slice E v) : total (fun z => body z w) T.sites =
      T.ft (indicator b) a * T.wave (y + -a) w.val := by
    unfold body
    rw [← total_mul (T.wave y w.val) (fun z => T.wave a z * indicator b (w.val+z)),
        T.shift,T.spectral,minus_wave]
    ac_rfl
  unfold System.ft
  simp only [expand]
  rw [exchange_sum body]
  simp only [swap]
  exact (total_mul _ (fun w : Slice E v => T.wave (y + -a) w.val) W.elems).symm

theorem kernel_vanish (B : Frame T) (y a : G) (different : mulN a v ≠ mulN y v) :
    kernelSum T W y a = 0 := by
  have ne : mulN (y + -a) v ≠ 0 := by
    rw [mulN_sum,mulN_neg]
    exact fun h => different (add_eq_zero h).symm
  obtain ⟨z,hz⟩ := Classical.not_forall.mp (fun all => ne (B.spectral _ all))
  rw [transpose] at hz
  exact vanishes W (fun w => T.wave (y + -a) w.val)
    (fun u w => T.spatial _ u.val w.val) (Part.item E (fun x => mulN x v) z) hz

omit [Law R] in
theorem ft_flip (bit : Bool) (f : Z → R) (a : G) :
    T.ft (fun z => flip bit (f z)) a = flip bit (T.ft f a) := by
  have point (z : Z) : flip bit (f z) * T.wave a z = flip bit (f z * T.wave a z) := by
    cases bit
    · rfl
    · exact neg_mul _ _
  simp only [System.ft,point]
  exact fold_flip T.sites (fun _ => bit) (fun z => f z * T.wave a z) bit
    (fun _ _ => rfl)

theorem restriction_signs (B : Frame T) {b c : Z → Bool}
    (al : ByFiber T v b c) (y : G) :
    ∃ bit, ∀ z, restriction T W c y z = flip bit (restriction T W b y z) := by
  obtain ⟨bit,common⟩ := al y
  refine ⟨bit,?_⟩
  have he : restriction T W c y = (fun z => flip bit (restriction T W b y z)) := by
    apply B.inject
    intro a
    rw [ft_flip,restriction_ft,restriction_ft]
    by_cases same : mulN a v = mulN y v
    · rw [common _ same]
      cases bit
      · rfl
      · exact neg_mul _ _
    · rw [kernel_vanish T W B _ _ same,Coeff.mul_comm,mul_zero_left,
        Coeff.mul_comm (T.ft _ _),mul_zero_left]
      have nz : -(0 : R) = 0 := (neg_unique (Ab.zero_add _)).symm
      cases bit <;> simp [flip,nz]
  exact fun z => congrFun he z

variable {T}

theorem by_fiber_equal (B : Frame T) (L : Axes G) {b c : Z → Bool}
    (al : ByFiber T L.v b c) : b = c := by
  have fin : FiniteList Z := ⟨T.sites,B.cover⟩
  obtain ⟨P⟩ := common_period fin
  obtain ⟨V⟩ := slice_listing P L.v fin
  let U := sliceTable B P L.v
  funext z
  have nd (d : Z → Bool) : (occupiedRow V d z).Nodup := filter_nd _ V.nd _
  have test (y : G) :
      U.spectrum (occupiedRow V c z) y = U.spectrum (occupiedRow V b z) y ∨
      U.spectrum (occupiedRow V c z) y = -U.spectrum (occupiedRow V b z) y := by
    obtain ⟨bit,h⟩ := restriction_signs T V B al y
    have eq := h z
    rw [restriction_sum T V B,restriction_sum T V B] at eq
    cases bit
    · exact Or.inl eq
    · exact Or.inr eq
  have key := U.signs_determine L.odd (odd_slice B L) (nd b) (nd c) test 0
  have mem (d : Z → Bool) : (0 : Slice P L.v) ∈ occupiedRow V d z ↔ d z = true := by
    rw [occupiedRow,List.mem_filter]
    change (_ ∧ d (0+z) = true) ↔ _
    rw [Ab.zero_add]
    exact ⟨fun h => h.2,fun h => ⟨V.all _,h⟩⟩
  rw [mem,mem] at key
  cases x : b z <;> cases y : c z <;> simp [x,y] at key ⊢

end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {b c : Z → Bool} {r : Nat}

theorem make_frame (T : System Z G R) (nd : T.sites.Nodup)
    (cover : ∀ x, x ∈ T.sites) (char : CharZero R)
    (sp : ∀ x, (∀ y, T.wave y x = 1) → x = 0)
    (fr : ∀ y, (∀ x, T.wave y x = 1) → y = 0)
    (C : Conjugation T) (roots : UnitRoots C) : Nonempty (Frame T) := by
  have bound : RankBound Z T.sites.length :=
    ⟨T.sites,Nat.le_refl _,fun x => ⟨x,0,mem_combo (cover x),Combo.zero _,
      by rw [show -(0 : Z) = 0 from (neg_unique (Ab.zero_add _)).symm,add_zero]⟩⟩
  obtain ⟨L,gs,_,span,_⟩ := prepare T (encoding C) (circle_roots C roots) ⟨_,cover⟩
    bound (lift_wave C) fr (fun x : G => x)
  obtain ⟨F⟩ := listing_exists (finite_span L.E span)
  exact ⟨⟨nd,cover,F,char,sp,fr⟩⟩

theorem finish (B : Frame T) (C : Conjugation T) (roots : UnitRoots C)
    (common : ∀ y, T.ft (indicator b) y ≠ 0 ↔ T.ft (indicator c) y ≠ 0)
    {ρ : Support T b → Circle C} (ratio : Ratios C b c ρ)
    (L : Axes G) {δ : G → Circle C} (glob : Global (freq T b) ρ δ)
    {χ : L.P (freq T b) → Bool} (sg : IsSign χ)
    (al : (signed (L.data (freq T b)) (freq T b) ρ δ).Aligned χ) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨t,h⟩ := align B roots common ratio glob L χ sg al
  exact ⟨t,fun x => congrFun (by_fiber_equal B L h) x⟩

theorem with_table (T : System Z G R) (nd : T.sites.Nodup)
    (cover : ∀ x, x ∈ T.sites) (char : CharZero R)
    (sp : ∀ x, (∀ y, T.wave y x = 1) → x = 0)
    (fr : ∀ y, (∀ x, T.wave y x = 1) → y = 0)
    (C : Conjugation T) (div : Division R) (roots : UnitRoots C)
    (act : CyclotomicAction R) (rank : 2 ≤ r) (bound : RankBound Z r)
    (same : SameCounts T.sites (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨B⟩ := make_frame T nd cover char sp fr C roots
  obtain ⟨common,ρ,rat,L,δ,glob,χ,sg,al,_⟩ :=
    recover_binary T rank ⟨_,cover⟩ bound same C div roots act fr
  exact finish B C roots common rat L glob sg al

end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum
variable {Z A R : Type} [Ab Z] [Ab A] [Coeff R] [OfNat R 1]

structure Dual (Z A : Type) [Ab Z] [Ab A] where
  eval : Z → A
  add : ∀ x y, eval (x+y) = eval x + eval y

namespace Dual

theorem ext {a b : Dual Z A} (eq : ∀ z, a.eval z = b.eval z) : a = b := by
  have h := funext eq
  cases a;cases b
  congr

instance : Ab (Dual Z A) where
  zero := ⟨fun _ => 0,fun _ _ => (Ab.zero_add 0).symm⟩
  add a b := ⟨fun z => a.eval z + b.eval z,by
    intro x y
    rw [a.add,b.add];ac_rfl⟩
  neg a := ⟨fun z => -a.eval z,by intro x y; rw [a.add,neg_sum]⟩
  assoc a b c := ext (fun z => Ab.assoc (a.eval z) (b.eval z) (c.eval z))
  comm a b := ext (fun z => Ab.comm (a.eval z) (b.eval z))
  zero_add a := ext (fun z => Ab.zero_add (a.eval z))
  neg_add a := ext (fun z => Ab.neg_add (a.eval z))

theorem order (E : Period Z) {x : Z} (nz : x ≠ 0) :
    ∃ m : Nat, 1 < m ∧ ∀ k : Nat, mulN x k = 0 → m ∣ k := by
  obtain ⟨m,⟨pos,ret⟩,least⟩ := least_hit (P := fun n => 0 < n ∧ mulN x n = 0)
    E.N ⟨E.pos,E.kill x⟩
  have ne : m ≠ 1 := by
    intro eq
    subst m
    exact nz (by simpa [mulN] using ret)
  refine ⟨m,by omega,?_⟩
  intro k hk
  have rem : mulN x (k%m) = 0 := by
    have sum : mulN x (k%m + m*(k/m)) = 0 := by rw [Nat.mod_add_div,hk]
    rwa [mulN_add,mulN_mul x m,ret,mulN_zero,add_zero] at sum
  by_cases h : k%m = 0
  · exact Nat.dvd_of_mod_eq_zero h
  · exact False.elim ((Nat.not_le_of_gt (Nat.mod_lt k pos))
      (least _ ⟨Nat.pos_of_ne_zero h,rem⟩))

def Rich (A : Type) [Ab A] := ∀ m : Nat, 1 < m → ∃ a : A, a ≠ 0 ∧ mulN a m = 0

theorem separates (L : Listing Z) (roots : Roots A) (rich : Rich A) (x : Z)
    (flat : ∀ h : Dual Z A, h.eval x = 0) : x = 0 := by
  apply Classical.byContradiction
  intro nz
  obtain ⟨E⟩ := common_period (show FiniteList Z from ⟨L.elems,L.all⟩)
  obtain ⟨m,gt,dvd⟩ := order E nz
  obtain ⟨a,ne,ha⟩ := rich m gt
  let H (y : Z) (b : A) := ∃ k : Nat, mulN x k = y ∧ mulN a k = b
  have ok : Partial H := by
    refine ⟨⟨0,rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨j,rfl,rfl⟩ ⟨k,rfl,rfl⟩
      exact ⟨j+k,mulN_add _ _ _,mulN_add _ _ _⟩
    · rintro _ ⟨k,hk,rfl⟩
      obtain ⟨n,rfl⟩ := dvd _ hk
      rw [mulN_mul,ha,mulN_zero]
  have span (z : Z) : Combo L.elems z := mem_combo (L.all _)
  obtain ⟨u,_,add,agree⟩ := ok.extend E.pos E.kill roots span
  have at_x := agree x a ⟨1,by simp [mulN],by simp [mulN]⟩
  exact ne (at_x.symm.trans (flat ⟨u,add⟩))

omit [Ab Z] in
theorem size_ne (L : Listing Z) (z : Z) (char : CharZero R) :
    total (fun _ => (1 : R)) L.elems ≠ 0 := by
  rw [total_constant]
  have pos := List.length_pos_of_mem (L.all z)
  intro h
  have eq := char L.elems.length 0 h
  omega

def system (L : Listing Z) (char : CharZero R) (e : Encoding A R) :
    System Z (Dual Z A) R where
  sites := L.elems
  invariant_sum x f := L.translate x f
  positive_size := size_ne L 0 char
  wave y x := e.val (y.eval x)
  spatial y x z := by rw [y.add,e.add]
  spectral a b x := e.add (a.eval x) (b.eval x)
  trivial x := e.zero

theorem spatial (L : Listing Z) (char : CharZero R) (e : Encoding A R)
    (roots : Roots A) (rich : Rich A)
    (x : Z) (flat : ∀ y, (system L char e).wave y x = 1) : x = 0 :=
  separates L roots rich x (fun h => e.faithful _ (flat h))

theorem spectral (L : Listing Z) (char : CharZero R) (e : Encoding A R)
    (y : Dual Z A) (flat : ∀ x, (system L char e).wave y x = 1) : y = 0 :=
  ext (fun x => e.faithful _ (flat x))

end Dual
end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum
variable {Z R : Type} [Ab Z] [Coeff R] [OfNat R 1]

structure Scalars (R : Type) [Coeff R] [OfNat R 1] where
  char : CharZero R
  div : Division R
  bar : R → R
  zero : bar 0 = 0
  add : ∀ a b, bar (a+b) = bar a + bar b
  mul : ∀ a b, bar (a*b) = bar a * bar b
  invol : ∀ a, bar (bar a) = a
  one : bar 1 = 1
  roots : ∀ m : Nat, 0 < m → ∀ a : R, a * bar a = 1 →
    ∃ z : R, z * bar z = 1 ∧ power z m = a
  rich : ∀ m : Nat, 1 < m → ∃ z : R, z * bar z = 1 ∧ z ≠ 1 ∧ power z m = 1

structure Phase (K : Scalars R) where
  val : R
  norm : val * K.bar val = 1

theorem Phase.ext {K : Scalars R} {x y : Phase K} (eq : x.val = y.val) : x = y := by
  cases x;cases y;congr

variable [Law R]
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

instance (K : Scalars R) : Ab (Phase K) where
  zero := ⟨1,by rw [K.one,Law.one]⟩
  add x y := ⟨x.val*y.val,by
    rw [K.mul,show x.val*y.val*(K.bar x.val*K.bar y.val) =
      (x.val*K.bar x.val)*(y.val*K.bar y.val) by ac_rfl,x.norm,y.norm,Law.one]⟩
  neg x := ⟨K.bar x.val,by rw [K.invol,Coeff.mul_comm];exact x.norm⟩
  assoc x y z := Phase.ext (Law.assoc x.val y.val z.val)
  comm x y := Phase.ext (Coeff.mul_comm x.val y.val)
  zero_add x := Phase.ext (Law.one x.val)
  neg_add x := Phase.ext ((Coeff.mul_comm _ _).trans x.norm)

def Phase.enc (K : Scalars R) : Encoding (Phase K) R where
  val := Phase.val
  zero := rfl
  add _ _ := rfl
  faithful _ h := Phase.ext h

theorem Phase.roots (K : Scalars R) : Roots (Phase K) := by
  intro m pos a
  obtain ⟨z,n,h⟩ := K.roots m pos a.val a.norm
  let q : Phase K := ⟨z,n⟩
  exact ⟨q,Phase.ext ((power_enc (Phase.enc K) q m).trans h)⟩

theorem Phase.rich (K : Scalars R) : Dual.Rich (Phase K) := by
  intro m gt
  obtain ⟨z,n,ne,h⟩ := K.rich m gt
  let q : Phase K := ⟨z,n⟩
  exact ⟨q, fun eq => ne (congrArg Phase.val eq),
    Phase.ext ((power_enc (Phase.enc K) q m).trans h)⟩

def conjugation (L : Listing Z) (K : Scalars R) :
    Conjugation (Dual.system L K.char (Phase.enc K)) where
  bar := K.bar
  zero := K.zero
  add := K.add
  mul := K.mul
  invol := K.invol
  one := K.one
  wave _ _ := rfl

theorem binary_upper {r : Nat} {b c : Z → Bool} (L : Listing Z)
    (K : Scalars R) (act : CyclotomicAction R)
    (rank : 2 ≤ r) (bound : RankBound Z r)
    (same : SameCounts L.elems (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) :=
  with_table (Dual.system L K.char (Phase.enc K)) L.nd L.all K.char
    (Dual.spatial L K.char (Phase.enc K) (Phase.roots K) (Phase.rich K))
    (Dual.spectral L K.char (Phase.enc K)) (conjugation L K)
    K.div K.roots act rank bound same

end FiveSpots.Fourier.Inversion

namespace FiveSpots.Fourier.Inversion.Transfer
open Gluing Gluing.Decomp Spectrum
variable {R : Type} [Coeff R] {xs : List R} {x y : R}

def Lattice (xs : List R) (x : R) : Prop :=
  ∃ u v, Combo xs u ∧ Combo xs v ∧ x = u + -v

theorem embed (h : Combo xs x) : Lattice xs x := ⟨x,0,h,Combo.zero _,by rw [show -(0:R) = 0 from (neg_unique (Ab.zero_add _)).symm,add_zero]⟩

theorem Lattice.add (h : Lattice xs x) (g : Lattice xs y) : Lattice xs (x+y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨u,v,hu,hv,rfl⟩ := g
  exact ⟨a+u,b+v,ha.add hu,hb.add hv,by rw [neg_sum];ac_rfl⟩

theorem Lattice.neg (h : Lattice xs x) : Lattice xs (-x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,by rw [neg_sum,neg_neg,Ab.comm]⟩

theorem Lattice.scale (h : Lattice xs x) (n : Nat) : Lattice xs (mulN x n) := by
  induction n with
  | zero => exact embed (Combo.zero _)
  | succ n ih => exact ih.add h

theorem Lattice.split {a : R} (h : Lattice (a::xs) x) :
    ∃ m n : Nat, ∃ z, Lattice xs z ∧ x + mulN a n = mulN a m + z := by
  obtain ⟨_,_,⟨m,u,hu,rfl⟩,⟨n,v,hv,rfl⟩,rfl⟩ := h
  refine ⟨m,n,u + -v,⟨u,v,hu,hv,rfl⟩,?_⟩
  rw [neg_sum]
  calc
    _ = mulN a m + (u + -v) + (-mulN a n + mulN a n) := by ac_rfl
    _ = _ := by simp

theorem Lattice.sub {a : R} (h : Lattice (a::xs) x) {d : Nat}
    (ha : Lattice xs (mulN a d)) : Lattice xs (mulN x d) := by
  obtain ⟨m,n,z,hz,eq⟩ := h.split
  have he := congrArg (fun t => mulN t d) eq
  simp only [mulN_sum,← mulN_mul] at he
  rw [Nat.mul_comm n d,Nat.mul_comm m d,mulN_mul,mulN_mul] at he
  have fin := (ha.scale m).add (hz.scale d)
  rw [← he] at fin
  have ans := fin.add (ha.scale n).neg
  rwa [Ab.assoc,add_neg,add_zero] at ans

theorem coord {a : R} (free : ¬∃ d : Nat, 0 < d ∧ Lattice xs (mulN a d))
    {m n : Nat} (hx : Lattice xs x) (hy : Lattice xs y)
    (eq : mulN a m + x = mulN a n + y) : m = n := by
  have aux {i j : Nat} {u v : R} (hu : Lattice xs u) (hv : Lattice xs v)
      (h : mulN a i + u = mulN a j + v) (lt : i < j) : False := by
    have he : mulN a (j-i) = u + -v := by
      calc
        _ = -mulN a i + (mulN a i + mulN a (j-i) + v) + -v := by
          rw [← Ab.assoc (-(mulN a i)),← Ab.assoc,Ab.neg_add,Ab.zero_add,Ab.assoc,add_neg,add_zero]
        _ = _ := by rw [← mulN_add,Nat.add_sub_of_le (by omega),← h,← Ab.assoc,Ab.neg_add,Ab.zero_add]
    exact free ⟨j-i,by omega,he.symm ▸ hu.add hv.neg⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (aux hy hx eq.symm))
    (Nat.le_of_not_gt (aux hx hy eq))

theorem no_torsion [OfNat R 1] [Law R] (char : CharZero R) (nz : x ≠ 0)
    {d : Nat} (pos : 0 < d) : mulN x d ≠ 0 := by
  intro h
  have eq : mulN (1:R) d * x = mulN x d :=
    by simpa only [Law.one] using map_times (fun r => r*x) (mul_zero_left x) (fun u v => Coeff.distrib u v x) 1 d
  have z : mulN (1:R) d = 0 := Law.cancel nz (by
    rw [Coeff.mul_comm,eq,h,Coeff.mul_comm,mul_zero_left])
  have := char d 0 z
  omega

theorem bound [OfNat R 1] [Law R] (char : CharZero R) (xs : List R) (x : R) (nz : x ≠ 0) :
    ∃ B : Nat, ∀ p : Nat, B < p → ∀ w, Lattice xs w → mulN w p ≠ x := by
  induction xs generalizing x with
  | nil =>
    refine ⟨0,fun p _ w hw eq => nz ?_⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    change u = 0 at hu
    change v = 0 at hv
    rw [← eq,hu,hv,add_neg,mulN_zero]
  | cons a xs ih =>
    by_cases dep : ∃ d : Nat, 0 < d ∧ Lattice xs (mulN a d)
    · obtain ⟨d,pos,ha⟩ := dep
      obtain ⟨B,lim⟩ := ih _ (no_torsion char nz pos)
      refine ⟨B,fun p gt w hw eq => lim p gt _ (hw.sub ha) ?_⟩
      rw [← mulN_mul,Nat.mul_comm,mulN_mul,eq]
    by_cases mem : Lattice (a::xs) x
    · obtain ⟨m,n,z,hz,base⟩ := mem.split
      obtain ⟨B,lim⟩ := ih _ nz
      refine ⟨B+m+n,?_⟩
      intro p gt w hw eq
      obtain ⟨i,j,u,hu,d⟩ := hw.split
      have e := congrArg (fun t => mulN t p) d
      simp only [mulN_sum,← mulN_mul,eq] at e
      have same : mulN a (m+j*p) + z = mulN a (i*p+n) + mulN u p := by
        rw [mulN_add,mulN_add]
        calc
          _ = mulN a m + z + mulN a (j*p) := by ac_rfl
          _ = mulN a (i*p) + mulN u p + mulN a n := by rw [← base,Ab.assoc,Ab.comm (mulN a n),← Ab.assoc,e]
          _ = _ := by ac_rfl
      have he := coord dep hz (hu.scale p) same
      have hij : i = j := by
        have bigger (s t : Nat) (lt : s < t) : s*p+p ≤ t*p :=
          by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right p lt
        have g := bigger i j
        have f := bigger j i
        omega
      subst j
      have hw' := congrArg (fun t => t + -mulN a i) d
      simp only [Ab.assoc,add_neg,add_zero] at hw'
      rw [← Ab.assoc,Ab.comm _ u,Ab.assoc,add_neg,add_zero] at hw'
      exact lim p (by omega) u hu (hw' ▸ eq)
    · exact ⟨0,fun p _ w hw eq => mem (eq ▸ hw.scale p)⟩

end FiveSpots.Fourier.Inversion.Transfer

namespace FiveSpots.Fourier.Inversion.Transfer
open Gluing Gluing.Decomp Spectrum

def bc : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bc n k + bc n (k+1)

theorem left_bc (n : Nat) : bc n 0 = 1 := by cases n <;> rfl
theorem beyond {n k : Nat} (lt : n < k) : bc n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bc,ih (by omega),ih (by omega)]
theorem edge (n : Nat) : bc n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bc,ih,beyond (by omega)]

theorem weighted (n k : Nat) :
    (k+1)*bc (n+1) (k+1) = (n+1)*bc n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [beyond (show 1 < k+1+1 by omega),beyond (by omega),Nat.mul_zero,Nat.mul_zero]
  | succ n ih =>
    rw [bc,Nat.mul_add,ih k,Nat.succ_mul (n+1)]
    cases k with
    | zero => simp only [left_bc,Nat.mul_one]; omega
    | succ k =>
      rw [Nat.succ_mul (k+1) (bc (n+1) (k+1)),ih k, bc.eq_4 n k, Nat.mul_add (n+1) (bc n k) (bc n (k+1))] <;> omega

theorem middle {p : Nat} (hp : IsPrime p) (i j : Nat) (eq : i+1+(j+1) = p) :
    p ∣ bc p (i+1) := by
  subst p
  have co := hp.coprime (m := i+1) (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  apply co.dvd_of_dvd_mul_left
  rw [Nat.add_succ,weighted]
  exact Nat.dvd_mul_right _ _

variable {R : Type} [Coeff R]

def diag (f : Nat → Nat → R) : Nat → R
  | 0 => f 0 0
  | n+1 => f 0 (n+1) + diag (fun i j => f (i+1) j) n

theorem diag_right (f : Nat → Nat → R) (n : Nat) :
    diag f (n+1) = diag (fun i j => f i (j+1)) n + f (n+1) 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [diag,ih,diag.eq_2 (fun i j => f i (j+1)) n,Ab.assoc]

theorem diag_add (f g : Nat → Nat → R) (n : Nat) :
    diag (fun i j => f i j + g i j) n = diag f n + diag g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [diag,diag.eq_2 f n,diag.eq_2 g n,ih (fun i j => f (i+1) j) (fun i j => g (i+1) j)]
    ac_rfl

theorem diag_mul (x : R) (f : Nat → Nat → R) (n : Nat) :
    diag (fun i j => x * f i j) n = x * diag f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [diag,diag.eq_2 f n,ih (fun i j => f (i+1) j),right_dist]

def pushA (f : Nat → Nat → R) : Nat → Nat → R
  | 0, _ => 0
  | i+1, j => f i j

def pushB (f : Nat → Nat → R) : Nat → Nat → R
  | _, 0 => 0
  | i, j+1 => f i j

theorem push_sum (f g : Nat → Nat → R) (n : Nat) :
    diag (fun i j => pushA f i j + pushB g i j) (n+1) = diag f n + diag g n := by
  rw [diag_add,diag,diag_right (pushB g),pushA,pushB,Ab.zero_add,add_zero]
  rfl

theorem through (x y : R) (k : Nat) : x * mulN y k = mulN (x*y) k :=
  map_times (fun v => x*v) (by rw [Coeff.mul_comm,mul_zero_left]) (right_dist x) _ _

theorem diag_congr {f g : Nat → Nat → R} (n : Nat)
    (h : ∀ i j, i+j=n → f i j = g i j) : diag f n = diag g n := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [diag,diag.eq_2 g n,h 0 _ (by omega)]
    exact congrArg (_ + ·) (ih (fun i j eq => h (i+1) j (by omega)))

variable [OfNat R 1] [Law R]
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

def term (x y : R) (i j : Nat) := mulN (power x i * power y j) (bc (i+j) i)

theorem expand (x y : R) (n : Nat) : power (x+y) n = diag (term x y) n := by
  induction n with
  | zero => simp [diag,term,bc,power,mulN,Law.one]
  | succ n ih =>
    let f := fun i j => x * term x y i j
    let g := fun i j => y * term x y i j
    have split : diag (term x y) (n+1) = diag (fun i j => pushA f i j + pushB g i j) (n+1) := by
      apply diag_congr
      intro i j ij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j => simp [g,pushA,pushB,term,left_bc,mulN,power,Law.one]
      | succ i =>
        cases j with
        | zero => simp [f,pushA,pushB,term,edge,mulN,power,System.right_one]
        | succ j =>
          simp only [f,g,pushA,pushB,term,power,through,Nat.succ_add,Nat.add_succ]
          rw [bc.eq_4 (i+j+1) i,mulN_add]
          congr 2 <;> ac_rfl
    rw [power,ih,Coeff.distrib,split,push_sum]
    unfold f g
    rw [diag_mul,diag_mul]
end FiveSpots.Fourier.Inversion.Transfer

namespace FiveSpots.Fourier.Inversion.Transfer
open Gluing Gluing.Decomp Spectrum
variable {R Z G : Type} [Coeff R] {xs : List R} {x y : R} {p : Nat}

def Closed (xs : List R) : Prop := ∀ x, x ∈ xs → ∀ y, y ∈ xs → x*y ∈ xs

theorem product (c : Closed xs) (hx : Combo xs x) (hy : Combo xs y) : Combo xs (x*y) := by
  apply transfer (map_combo (fun v => x*v) (by rw [Coeff.mul_comm,mul_zero_left]) (right_dist x) hy)
  intro v hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  apply transfer (map_combo (fun u => u*b) (mul_zero_left _) (fun a d => Coeff.distrib a d b) hx)
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  exact mem_combo (c _ ha _ hb)

theorem diag_error (f : Nat → Nat → R) (n : Nat)
    (h : ∀ i j, i+j=n → ∃ w, Combo xs w ∧ f i j = mulN w p) :
    ∃ w, Combo xs w ∧ diag f n = mulN w p := by
  induction n generalizing f with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    obtain ⟨a,ha,ea⟩ := h 0 (n+1) (Nat.zero_add _)
    obtain ⟨b,hb,eb⟩ := ih (fun i j => f (i+1) j) (fun i j eq => h _ j (by omega))
    exact ⟨a+b,ha.add hb,by rw [diag,ea,eb,mulN_sum]⟩

variable [OfNat R 1] [Law R]

theorem positive_power (c : Closed xs) (hx : Combo xs x) (n : Nat) :
    Combo xs (power x (n+1)) := by
  induction n with
  | zero =>
    rw [power,power,System.right_one]
    exact hx
  | succ n ih => exact product c hx ih

theorem binomial_prime (c : Closed xs) (hx : Combo xs x) (hy : Combo xs y)
    (hp : IsPrime p) :
    ∃ w, Combo xs w ∧ power (x+y) p = power x p + power y p + mulN w p := by
  obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2,by have := hp.1;omega⟩
  let f (i j : Nat) := term x y (i+1) (j+1)
  have h (i j : Nat) (eq : i+j=n) : ∃ w, Combo xs w ∧ f i j = mulN w (n+2) := by
    obtain ⟨m,hm⟩ := middle hp i j (by omega)
    have hxy := product c (positive_power c hx i) (positive_power c hy j)
    refine ⟨_,times_mem hxy m,?_⟩
    unfold f term
    rw [show i+1+(j+1) = n+2 by omega,← mulN_mul,Nat.mul_comm m,← hm]
  obtain ⟨w,hw,eq⟩ := diag_error f n h
  refine ⟨w,hw,?_⟩
  have fst : term x y 0 (n+2) = power y (n+2) := by
    rw [term,Nat.zero_add,left_bc,power,Law.one,mulN,mulN,Ab.zero_add]
  have lst : term x y (n+2) 0 = power x (n+2) := by
    rw [term,Nat.add_zero,edge,power.eq_1 y,System.right_one,mulN,mulN,Ab.zero_add]
  rw [expand,diag,diag_right,fst,lst,← eq]
  unfold f
  ac_rfl

theorem list_prime {I : Type} (c : Closed xs) (f : I → R) (mem : ∀ i, f i ∈ xs)
    (hp : IsPrime p) (l : List I) :
    ∃ w, Combo xs w ∧ power (total f l) p =
      total (fun i => power (f i) p) l + mulN w p := by
  have sub (s : List I) : Combo xs (total f s) := by
    induction s with
    | nil => exact Combo.zero _
    | cons i s ih => exact (mem_combo (mem i)).add ih
  induction l with
  | nil =>
    refine ⟨0,Combo.zero _,?_⟩
    cases p with
    | zero => have := hp.1; omega
    | succ p => rw [total,total,power,mul_zero_left,mulN_zero,add_zero]
  | cons i l ih =>
    obtain ⟨v,hv,ev⟩ := ih
    obtain ⟨w,hw,ew⟩ := binomial_prime c (mem_combo (mem i)) (sub l) hp
    exact ⟨v+w,hv.add hw,by rw [total,total,ew,ev,mulN_sum];ac_rfl⟩

end FiveSpots.Fourier.Inversion.Transfer

namespace FiveSpots.Fourier.Inversion.Transfer
open Gluing Gluing.Decomp Spectrum

theorem sieve (B k : Nat) : ∃ d, 0 < d ∧ Nat.Coprime d k ∧
    ∀ p : Nat, IsPrime p → p ≤ B → ¬p ∣ k → p ∣ d := by
  induction B with
  | zero => exact ⟨1,by decide,by simp,fun _ hp _ _ => by have := hp.1; omega⟩
  | succ B ih =>
    obtain ⟨d,pos,co,cov⟩ := ih
    by_cases keep : IsPrime (B+1) ∧ ¬(B+1) ∣ k
    · refine ⟨(B+1)*d,Nat.mul_pos (by omega) pos,(keep.1.coprime keep.2).mul_left co,?_⟩
      intro p hp le skip
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact Nat.dvd_mul_left_of_dvd (cov p hp (by omega) skip) _
      · exact Nat.dvd_mul_right _ _
    · refine ⟨d,pos,co,?_⟩
      intro p hp le skip
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact cov p hp (by omega) skip
      · exact False.elim (keep ⟨hp,skip⟩)

theorem avoid (B : Nat) {n k : Nat} (pos : 0 < n) (unit : Nat.Coprime k n) :
    ∃ d, 0 < k+n*d ∧ ∀ p, IsPrime p → p ∣ k+n*d → B < p := by
  obtain ⟨d,hd,co,cov⟩ := sieve B k
  refine ⟨d,by have := Nat.mul_pos pos hd;omega,?_⟩
  intro p hp dvd
  apply Nat.lt_of_not_ge
  intro le
  by_cases hk : p ∣ k
  · have one := ((unit.mul_right co.symm).coprime_dvd_left hk).eq_one_of_dvd
      ((Nat.dvd_add_iff_right hk).mpr dvd)
    have := hp.1
    omega
  · exact hk ((Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd (cov p hp le hk) n)).mpr dvd)

variable {G : Type} [Ab G]

theorem by_primes (P : G → Prop) (B : Nat)
    (step : ∀ y p, IsPrime p → B < p → P y → P (mulN y p))
    (y : G) (hy : P y) {n k : Nat} (pos : 0 < n) (unit : Nat.Coprime k n)
    (ann : mulN y n = 0) : P (mulN y k) := by
  have lift (m : Nat) (mp : 0 < m) (good : ∀ p, IsPrime p → p ∣ m → B < p) :
      P (mulN y m) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases one : m = 1
      · simpa only [one,mulN,Ab.zero_add] using hy
      obtain ⟨p,hp,hdiv⟩ := prime_factor (N := m) (by omega)
      have lt := Nat.div_lt_self mp hp.1
      have lo := Nat.div_pos (Nat.le_of_dvd mp hdiv) (by have := hp.1;omega)
      have hd : m/p ∣ m := ⟨p,(Nat.div_mul_cancel hdiv).symm⟩
      have h := step _ p hp (good p hp hdiv) (ih _ lt lo (fun q hq dv => good q hq (Nat.dvd_trans dv hd)))
      rwa [← mulN_mul,Nat.div_mul_cancel hdiv] at h
  obtain ⟨d,hd,all⟩ := avoid B pos unit
  have h := lift _ hd all
  rwa [mulN_add,mulN_mul,ann,mulN_zero,add_zero] at h

theorem uniform {I : Type} (l : List I) (Q : I → Nat → Prop)
    (h : ∀ i, ∃ B, ∀ p : Nat, B < p → Q i p) :
    ∃ B, ∀ i, i ∈ l → ∀ p : Nat, B < p → Q i p := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨b,hi⟩ := h i
    obtain ⟨d,hl⟩ := ih
    refine ⟨b+d,?_⟩
    intro j hj p gt
    rcases List.mem_cons.mp hj with rfl | mem
    · exact hi _ (by omega)
    · exact hl _ mem _ (by omega)

end FiveSpots.Fourier.Inversion.Transfer

namespace FiveSpots.Fourier.Inversion.Transfer
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R}

theorem force (char : CharZero R) (xs vs : List R) :
    ∃ B, ∀ v, v ∈ vs → ∀ p : Nat, B < p →
      ∀ w, Combo xs w → v + mulN w p = 0 → v = 0 := by
  apply uniform
  intro v
  by_cases zv : v = 0
  · exact ⟨0,fun _ _ _ _ _ => zv⟩
  obtain ⟨B,lim⟩ := bound char xs v zv
  refine ⟨B,?_⟩
  intro p gt w hw eq
  have he := neg_unique ((Ab.comm _ _).trans eq)
  exact False.elim (lim _ gt _ (embed hw).neg (by rw [mulN_neg,← he]))

theorem big_prime (B : Frame T) (l : List Z) (y : G) :
    ∃ b, ∀ p : Nat, b < p → IsPrime p → total (T.wave y) l = 0 →
      total (T.wave (mulN y p)) l = 0 := by
  let xs := T.sites.map (T.wave y)
  have mem (z : Z) : T.wave y z ∈ xs := List.mem_map.mpr ⟨_,B.cover z,rfl⟩
  have cl : Closed xs := by
    intro u hu v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    rw [← T.spatial]
    exact mem _
  let vals := B.F.elems.map (fun a => total (T.wave a) l)
  obtain ⟨b,elim⟩ := force B.char xs vals
  refine ⟨b,?_⟩
  intro p gt hp zero
  have hv : total (T.wave (mulN y p)) l ∈ vals :=
    List.mem_map.mpr ⟨_,B.F.all (mulN y p),rfl⟩
  obtain ⟨w,hw,eq⟩ := list_prime cl (T.wave y) mem hp l
  apply elim _ hv p gt w hw
  rw [zero] at eq
  have z : power (0:R) p = 0 := by
    cases p with
    | zero => have := hp.1;omega
    | succ p => rw [power,mul_zero_left]
  simp only [z,← wave_power] at eq
  exact eq.symm

theorem zero_transfer (B : Frame T) (l : List Z) {n k : Nat} {y : G}
    (pos : 0 < n) (unit : Nat.Coprime k n) (ann : mulN y n = 0)
    (zero : total (T.wave y) l = 0) : total (T.wave (mulN y k)) l = 0 := by
  obtain ⟨b,good⟩ := uniform B.F.elems (fun z p => IsPrime p →
    total (T.wave z) l = 0 → total (T.wave (mulN z p)) l = 0) (big_prime B l)
  exact by_primes (fun z => total (T.wave z) l = 0) b
    (fun z p hp gt => good z (B.F.all z) p gt hp) y zero pos unit ann

theorem closed_support (B : Frame T) (b : Z → Bool) :
    UnitClosed (freq T b) := by
  intro i k a rev
  have nz : T.ft (indicator b) (mulN (freq T b i) k) ≠ 0 := by
    rcases reverse_period rev with z | id | ⟨n,pos,co,ann⟩
    · rw [z,mulN_zero,← z]; exact i.property
    · rw [id,mulN,mulN,Ab.zero_add];exact i.property
    · intro bad
      rw [occupied] at bad
      have h := zero_transfer B _ pos co ann bad
      rw [rev,← occupied] at h
      exact i.property h
  exact ⟨⟨_,nz⟩,rfl⟩

end FiveSpots.Fourier.Inversion.Transfer

namespace FiveSpots.Fourier.Inversion
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {b c : Z → Bool} {r : Nat}

theorem from_frame (B : Frame T) (C : Conjugation T) (div : Division R)
    (roots : UnitRoots C) (rank : 2 ≤ r) (bound : RankBound Z r)
    (same : SameCounts T.sites (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  have pair := pairs_of_counts same (by omega)
  obtain ⟨ρ,ratio,_⟩ := unique_ratios C div pair
  obtain ⟨L,δ,glob,χ,sg,al,_⟩ :=
    recover_from_rank T rank ⟨_,B.cover⟩ bound (to_decks T same) (encoding C)
      (circle_roots C roots) (lift_wave C) B.spectral (fun i => i.property)
      ratio (Transfer.closed_support B b)
  exact finish B C roots (common_support C pair) ratio L glob sg al

theorem upper_from_scalars (K : Scalars R) (L : Listing Z)
    (rank : 2 ≤ r) (bound : RankBound Z r)
    (same : SameCounts L.elems (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨B⟩ := make_frame (Dual.system L K.char (Phase.enc K)) L.nd L.all K.char
    (Dual.spatial L K.char (Phase.enc K) (Phase.roots K) (Phase.rich K))
    (Dual.spectral L K.char (Phase.enc K)) (conjugation L K) K.roots
  exact from_frame B (conjugation L K) K.div K.roots rank bound same

end FiveSpots.Fourier.Inversion

/-! Four counts imply that every supported phase has finite order.
For each power of the phases, the unnormalised inverse has only two
possible values. We obtain this directly from convolution and the
idempotence of a binary pattern, without positivity or division. -/
namespace FiveSpots.Fourier.Inversion.Cyclic
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {b : Z → Bool}
local instance : Std.Associative (α := R) (· * ·) := ⟨Law.assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨Coeff.mul_comm⟩

def synthesis (B : Frame T) (u : G → R) (x : Z) : R :=
  total (fun a => T.wave a (-x) * u a) B.F.elems

def mass (T : System Z G R) : R := total (fun _ => 1) T.sites

theorem ft_synthesis_mul (B : Frame T) (u : G → R) (g : Z → R) (y : G) :
    T.ft (fun x => synthesis B u x * g x) y =
    total (fun a => u a * T.ft g (y + -a)) B.F.elems := by
  let body (x : Z) (a : G) := u a * (g x * T.wave (y + -a) x)
  have point (x : Z) : synthesis B u x * g x * T.wave y x =
      total (body x) B.F.elems := by
    rw [Law.assoc,Coeff.mul_comm,synthesis,total_mul]
    apply congrArg (fun h => total h B.F.elems)
    funext a
    unfold body
    rw [T.spectral,minus_wave]
    ac_rfl
  unfold System.ft
  simp only [point]
  rw [exchange_sum body]
  apply congrArg (fun h => total h B.F.elems)
  funext a
  rw [total_mul]

theorem ft_synthesis (B : Frame T) (u : G → R) (y : G) :
    T.ft (synthesis B u) y = u y * mass T := by
  have h := ft_synthesis_mul B u (fun _ => 1) y
  simp only [System.right_one] at h
  rw [h]
  let f := fun a => u a * T.ft (fun _ => 1) (y + -a)
  have vanish (a : G) (ne : a ≠ y) : f a = 0 := by
    have not0 : y + -a ≠ 0 := fun e => ne (add_eq_zero e).symm
    have hz : T.ft (fun _ => 1) (y + -a) = 0 := by
      simpa only [System.ft,Law.one] using B.orthogonal_sites not0
    unfold f
    rw [hz,Coeff.mul_comm,mul_zero_left]
  rw [at_one B.F y f vanish]
  simp only [f,add_neg,System.ft,T.trivial,Law.one,mass]

theorem binary_convolution (B : Frame T) (b : Z → Bool) (y : G) :
    total (fun a => T.ft (indicator b) a * T.ft (indicator b) (y + -a)) B.F.elems =
    B.scale * T.ft (indicator b) y := by
  have point (x : Z) :
      synthesis B (T.ft (indicator b)) x * indicator b x = B.scale * indicator b x := by
    rw [synthesis,B.inverse_sum]
    cases h : b x
    · simp only [indicator,h,Bool.false_eq_true,ite_false,mul_zero_left]
      rw [Coeff.mul_comm,mul_zero_left]
    · simp [indicator,h,Law.one,System.right_one]
  rw [← ft_synthesis_mul]
  simp only [point,System.ft,Law.assoc,total_mul]

/-- A phase factor compatible with all nonzero pairs preserves
the quadratic convolution identity for binary data. -/
theorem twisted_binary (B : Frame T) (b : Z → Bool) (p : G → R)
    (pairs : ∀ a d, T.ft (indicator b) a ≠ 0 → T.ft (indicator b) d ≠ 0 →
      p (a+d) = p a * p d) (z : Z) :
    let u := fun a => T.ft (indicator b) a * p a
    synthesis B u z = 0 ∨ synthesis B u z = B.scale := by
  let F := T.ft (indicator b)
  let u := fun a => F a * p a
  let H := synthesis B u
  have h (y a : G) :
      u a * T.ft H (y + -a) = (p y * mass T) * (F a * F (y + -a)) := by
    unfold H
    rw [ft_synthesis]
    unfold u
    by_cases one : F a = 0
    · rw [one,mul_zero_left,mul_zero_left,mul_zero_left,Coeff.mul_comm,mul_zero_left]
    by_cases two : F (y + -a) = 0
    · have z0 (r : R) : r*0 = 0 := by rw [Coeff.mul_comm,mul_zero_left]
      simp only [two,mul_zero_left,z0]
    have e := pairs a (y + -a) one two
    rw [Ab.comm y,← Ab.assoc,add_neg,Ab.zero_add] at e
    rw [e];ac_rfl
  have sq : (fun x => H x * H x) = (fun x => B.scale * H x) := by
    apply B.inject
    intro y
    have left : T.ft (fun x => H x * H x) y =
        total (fun a => u a * T.ft H (y + -a)) B.F.elems := ft_synthesis_mul B u H y
    have right : T.ft (fun x => B.scale * H x) y = B.scale * T.ft H y := by
      simp only [System.ft,Law.assoc,total_mul]
    rw [left,right]
    simp only [h]
    rw [← total_mul (p y * mass T) (fun a => F a * F (y + -a)),binary_convolution B b y]
    unfold H
    rw [ft_synthesis]
    unfold u F
    ac_rfl
  change H z = 0 ∨ H z = B.scale
  by_cases zero : H z = 0
  · exact Or.inl zero
  · exact Or.inr (Law.cancel zero ((congrFun sq z).trans (Coeff.mul_comm _ _)))

theorem origin_supported (B : Frame T) (i : Support T b) :
    T.ft (indicator b) 0 ≠ 0 := by
  intro hz
  rw [occupied] at hz
  rw [show T.wave 0 = fun _ => (1:R) from funext T.trivial,total_constant] at hz
  have len := B.char _ 0 hz
  have emp : T.sites.filter b = [] := List.eq_nil_of_length_eq_zero len
  apply i.property
  rw [occupied,emp,total]

theorem support_neg (C : Conjugation T) (b : Z → Bool) : Opposites (freq T b) := by
  intro i
  apply (exact_support _).mpr
  rw [← reflected C b]
  intro bad
  apply i.property
  change T.ft (indicator b) (freq T b i) = 0
  rw [← C.invol (T.ft (indicator b) (freq T b i)),bad,C.zero]

variable {C : Conjugation T} {ρ : Support T b → Circle C}

theorem extended_phase (B : Frame T) (rel : Relations 4 (freq T b) ρ) :
    ∃ Φ : G → Circle C, MatchesPairs (freq T b) ρ Φ ∧
      ∀ i, Φ (freq T b i) = ρ i := by
  obtain ⟨Φ,matchp⟩ := rel.pairs (by decide) (support_neg C b)
  refine ⟨Φ,matchp,?_⟩
  intro i
  let o : Support T b := ⟨0,origin_supported B i⟩
  have hz : freq T b o = 0 := rfl
  have hρ : ρ o = 0 := by
    have h := rel [o] (by simp) (by simp only [total,hz,add_zero])
    simpa only [total,add_zero] using h
  simpa only [hz,hρ,add_zero] using matchp i o

omit [Ab Z] in
theorem finite_patterns (L : Listing Z) : FiniteList (Z → Bool) := by
  classical
  have aux (xs : List Z) : ∃ ls : List (Z → Bool),
      ∀ g : Z → Bool, ∃ h, h ∈ ls ∧ ∀ x, x ∈ xs → h x = g x := by
    induction xs with
    | nil => exact ⟨[fun _ => false],fun _ => ⟨fun _ => false,by simp,by simp⟩⟩
    | cons x xs ih =>
      obtain ⟨ls,fill⟩ := ih
      let update := fun (h : Z → Bool) (a : Bool) (z : Z) => if z = x then a else h z
      refine ⟨ls.flatMap (fun h => [update h false,update h true]),?_⟩
      intro g
      obtain ⟨h,mem,eq⟩ := fill g
      refine ⟨update h (g x),List.mem_flatMap.mpr ⟨h,mem,?_⟩,?_⟩
      · cases g x <;> simp
      · intro z hz
        by_cases same : z = x
        · rw [same]; simp [update]
        · have tail := (List.mem_cons.mp hz).resolve_left same
          simp only [update,ite_eq_right same,eq z tail]
  obtain ⟨ls,fill⟩ := aux L.elems
  refine ⟨ls,?_⟩
  intro g
  obtain ⟨h,mem,eq⟩ := fill g
  have ident : h = g := funext (fun z => eq z (L.all z))
  exact ident ▸ mem

omit [Ab Z] [OfNat R 1] [Law R] in
theorem repeat_binary (L : Listing Z) (H : Nat → Z → R) (s : R)
    (values : ∀ n x, H n x = 0 ∨ H n x = s) :
    ∃ i j : Nat, i < j ∧ H i = H j := by
  classical
  obtain ⟨ls,all⟩ := finite_patterns L
  let f := fun (n : Nat) (x : Z) => if H n x = 0 then false else true
  obtain ⟨i,j,lt,eq⟩ := pigeon ls all f
  refine ⟨i,j,lt,?_⟩
  funext x
  have same := congrFun eq x
  have elem (n : Nat) : H n x = if f n x then s else 0 := by
    by_cases zero : H n x = 0
    · simp [f,zero]
    · simpa [f,zero] using (values n x).resolve_left zero
  rw [elem i,elem j,same]

theorem phase_torsion (B : Frame T) (C : Conjugation T) {b : Z → Bool}
    {ρ : Support T b → Circle C} (rel : Relations 4 (freq T b) ρ) :
    ∀ i, ∃ d : Nat, 0 < d ∧ mulN (ρ i) d = 0 := by
  obtain ⟨Φ,pair,ext⟩ := extended_phase B rel
  let p := fun (n : Nat) (a : G) => (mulN (Φ a) n).val
  have rule (n : Nat) (a d : G) (ha : T.ft (indicator b) a ≠ 0)
      (hd : T.ft (indicator b) d ≠ 0) : p n (a+d) = p n a * p n d := by
    let i : Support T b := ⟨a,ha⟩
    let j : Support T b := ⟨d,hd⟩
    have e : Φ (a+d) = Φ a + Φ d := by
      change Φ (freq T b i + freq T b j) = Φ (freq T b i) + Φ (freq T b j)
      rw [pair i j,ext i,ext j]
    unfold p
    rw [e,mulN_sum]
    rfl
  let u := fun n a => T.ft (indicator b) a * p n a
  obtain ⟨m,n,lt,eq⟩ := repeat_binary B.sites (fun k => synthesis B (u k)) B.scale
    (fun k => twisted_binary B b (p k) (rule k))
  intro i
  let a := freq T b i
  have h : u m a * mass T = u n a * mass T := by
    rw [← ft_synthesis B,← ft_synthesis B,eq]
  have prod : u m a = u n a :=
    Law.cancel (show mass T ≠ 0 from T.positive_size)
      ((Coeff.mul_comm _ _).trans (h.trans (Coeff.mul_comm _ _)))
  have same : p m a = p n a :=
    Law.cancel (show T.ft (indicator b) a ≠ 0 from i.property) prod
  have same' : mulN (ρ i) m = mulN (ρ i) n := by
    apply Circle.ext
    rw [← ext i]
    exact same
  refine ⟨n-m,by omega,?_⟩
  have cancel : mulN (ρ i) m + mulN (ρ i) (n-m) = mulN (ρ i) m := by
    rw [← mulN_add,Nat.add_sub_of_le (by omega),same']
  calc
    _ = (-mulN (ρ i) m + mulN (ρ i) m) + mulN (ρ i) (n-m) := by simp
    _ = 0 := by rw [Ab.assoc,cancel,Ab.neg_add]


end FiveSpots.Fourier.Inversion.Cyclic

/-!
Order reduction for the four-term argument. For a supported frequency
killed by n, begin with a common period N of the frequency and phase.
Every even multiple of n is a difference of two units modulo N, so it
kills the phase as well. When n is odd, the unit 3n - 2 modulo 2n
corresponds to the frequency -2s. A three-term relation removes the
remaining factor of two. No totient or field-degree calculation is needed.
-/

namespace FiveSpots.Fourier.Inversion.Cyclic
open Gluing Gluing.Decomp Spectrum

variable {I G A : Type} [Ab G] [Ab A] {s : I → G} {ρ : I → A}

theorem orbit_point (unit : UnitClosed s) (i : I) {N k : Nat}
    (pos : 0 < N) (kill : mulN (s i) N = 0) (co : Nat.Coprime k N) :
    ∃ j, s j = mulN (s i) k := by
  by_cases zero : k = 0
  · subst k
    have one := co.gcd_eq_one
    rw [Nat.gcd_zero_left] at one
    rw [one] at kill
    exact ⟨i,by simpa only [mulN,Ab.zero_add] using kill⟩
  obtain ⟨u,v,eq⟩ := inverse (Nat.pos_of_ne_zero zero) pos co
  apply unit i k u
  rw [← mulN_mul,eq,mulN_add,mulN_mul _ N,kill,mulN_zero,add_zero]
  simp only [mulN,Ab.zero_add]

theorem diff_test {x : A} {N a b m : Nat} (kill : mulN x N = 0)
    (eq : a + N*m = 2*m+b) :
    mulN x a = mulN x b ↔ mulN x (2*m) = 0 := by
  have h := congrArg (mulN x) eq
  rw [mulN_add,mulN_mul _ N,kill,mulN_zero,add_zero,mulN_add] at h
  rw [h]
  constructor
  · intro he
    have u := congrArg (fun z => z + -mulN x b) he
    simpa only [Ab.assoc,add_neg,add_zero] using u
  · intro he
    rw [he,Ab.zero_add]

theorem odd_minus_two {n : Nat} (odd : n % 2 = 1) :
    ∃ k : Nat, Nat.Coprime k (2*n) ∧ k+2 = n + 2*n := by
  let k := 3*n-2
  have eq : k+2 = n + 2*n := by unfold k; omega
  have co : Nat.Coprime k 2 := by
    apply Nat.Coprime.symm
    unfold Nat.Coprime
    rw [Nat.gcd_rec,show k%2=1 by omega,Nat.gcd_one_left]
  have h : Nat.Coprime k (k+2) := by
    unfold Nat.Coprime
    rw [Nat.gcd_self_add_right];exact co
  have div : n ∣ k+2 := ⟨3,by omega⟩
  exact ⟨k,co.mul_right (h.coprime_dvd_right div),eq⟩

theorem phase_order (rel : Relations 4 s ρ) (unit : UnitClosed s)
    (torsion : ∀ i, ∃ d : Nat, 0 < d ∧ mulN (ρ i) d = 0)
    (transport : ∀ (i j : I) (n k : Nat), 0 < n → Nat.Coprime k n →
      mulN (s i) n = 0 → mulN (ρ i) n = 0 → s j = mulN (s i) k → ρ j = mulN (ρ i) k) :
    ∀ (i : I) (n : Nat), 0 < n → mulN (s i) n = 0 → mulN (ρ i) n = 0 := by
  intro i n pos ann
  obtain ⟨d,dp,hd⟩ := torsion i
  have np := Nat.mul_pos pos dp
  have sn : mulN (s i) (n*d) = 0 := by rw [mulN_mul,ann,mulN_zero]
  have rn : mulN (ρ i) (n*d) = 0 := by rw [Nat.mul_comm,mulN_mul,hd,mulN_zero]
  have even (m : Nat) (zero : mulN (s i) (2*m) = 0) : mulN (ρ i) (2*m) = 0 := by
    obtain ⟨a,b,ca,cb,eq⟩ := unit_difference np m
    obtain ⟨j,hj⟩ := orbit_point unit i np sn ca
    have hj' := hj.trans ((diff_test sn eq).mpr zero)
    have e := transport i j _ _ np ca sn rn hj
    have f := transport i j _ _ np cb sn rn hj'
    exact (diff_test rn eq).mp (e.symm.trans f)
  rcases Nat.mod_two_eq_zero_or_one n with ev | odd
  · have eq : 2*(n/2) = n := by omega
    exact eq ▸ even (n/2) (eq.symm ▸ ann)
  have twice : mulN (s i) (2*n) = 0 := by rw [Nat.mul_comm,mulN_mul,ann,mulN_zero]
  have twice' := even n twice
  obtain ⟨k,co,eq⟩ := odd_minus_two odd
  have pos' : 0 < 2*n := by omega
  obtain ⟨j,hj⟩ := orbit_point unit i pos' twice co
  have ej := transport i j _ _ pos' co twice twice' hj
  have seq : total s [j,i,i] = 0 := by
    have he : mulN (s i) (k+2) = 0 := by rw [eq,mulN_add,ann,twice,add_zero]
    rw [mulN_add] at he
    simpa only [total,hj,add_zero,mulN,Ab.zero_add] using he
  have req := rel [j,i,i] (by simp only [List.length_cons,List.length_nil];omega) seq
  have key : mulN (ρ i) (k+2) = 0 := by
    rw [mulN_add]
    simpa only [total,ej,add_zero,mulN,Ab.zero_add] using req
  rwa [eq,mulN_add,twice',add_zero] at key

theorem reversible_period (fin : FiniteList G) {x : G} {k a : Nat}
    (rev : mulN (mulN x k) a = x) : ∃ n : Nat, 0 < n ∧ Nat.Coprime k n ∧ mulN x n = 0 := by
  rw [← mulN_mul] at rev
  by_cases small : k*a = 0
  · rw [small,mulN] at rev
    exact ⟨1,by decide,Nat.coprime_one_right _,by rw [← rev,mulN_zero]⟩
  by_cases single : k*a = 1
  · have dv : k ∣ 1 := single ▸ Nat.dvd_mul_right k a
    obtain ⟨n,pos,ann⟩ := element_period fin x
    exact ⟨n,pos,by rw [Nat.eq_one_of_dvd_one dv];exact Nat.coprime_one_left _,ann⟩
  have pos : 0 < k*a := by omega
  have ann : mulN x (k*a-1) = 0 := by
    have eq : mulN x (k*a-1) + x = x := by
      change mulN x (k*a-1+1) = x
      rwa [Nat.sub_add_cancel pos]
    calc
      _ = mulN x (k*a-1) + (x + -x) := by simp only [add_neg,add_zero]
      _ = 0 := by rw [← Ab.assoc,eq,add_neg]
  exact ⟨k*a-1,by omega,
    Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_right k a) (negative_unit pos).symm,ann⟩

theorem unit_law (rel : Relations 4 s ρ) (unit : UnitClosed s)
    (torsion : ∀ i, ∃ d : Nat, 0 < d ∧ mulN (ρ i) d = 0)
    (transport : ∀ (i j : I) (n k : Nat), 0 < n → Nat.Coprime k n →
      mulN (s i) n = 0 → mulN (ρ i) n = 0 → s j = mulN (s i) k → ρ j = mulN (ρ i) k)
    (fin : FiniteList G) :
    ∀ (i j : I) (k a : Nat), mulN (mulN (s i) k) a = s i →
      s j = mulN (s i) k → ρ j = mulN (ρ i) k := by
  intro i j k a rev eq
  obtain ⟨n,pos,co,ann⟩ := reversible_period fin rev
  exact transport i j n k pos co ann (phase_order rel unit torsion transport i n pos ann) eq

end FiveSpots.Fourier.Inversion.Cyclic

/-!
The four-term local rule. The phase-order theorem gives a common
period for each frequency and its phase. A difference of two units
then realizes every doubled multiple on both sides simultaneously.
-/

namespace FiveSpots.Fourier.Inversion.Cyclic
open Gluing Gluing.Decomp Spectrum

variable {I G A : Type} [Ab G] [Ab A] {s : I → G} {ρ : I → A}

theorem period_pair {x : A} {n a b m : Nat} (kill : mulN x n = 0)
    (eq : a+n*m = 2*m+b) :
    mulN x a + -mulN x b = dbl (mulN x m) := by
  have h := congrArg (mulN x) eq
  rw [mulN_add,mulN_mul _ n,kill,mulN_zero,add_zero,mulN_add,Nat.two_mul,mulN_add] at h
  rw [h,Ab.assoc,add_neg,add_zero]
  rfl

theorem local_four (rel : Relations 4 s ρ) (unit : UnitClosed s)
    (torsion : ∀ i, ∃ d : Nat, 0 < d ∧ mulN (ρ i) d = 0)
    (transport : ∀ (i j : I) (n k : Nat), 0 < n → Nat.Coprime k n →
      mulN (s i) n = 0 → mulN (ρ i) n = 0 → s j = mulN (s i) k → ρ j = mulN (ρ i) k)
    (fin : FiniteList G) (neg : Opposites s) :
    ∃ Φ : G → A, LocalRule s ρ Φ := by
  obtain ⟨Φ,matchΦ⟩ := rel.pairs (by decide) neg
  have evaluate (i : I) (m : Nat) :
      Φ (dbl (mulN (s i) m)) = dbl (mulN (ρ i) m) := by
    obtain ⟨n,pos,ann⟩ := element_period fin (s i)
    have pann := phase_order rel unit torsion transport i n pos ann
    obtain ⟨a,b,ca,cb,diff⟩ := unit_difference pos m
    obtain ⟨u,hu⟩ := orbit_point unit i pos ann ca
    obtain ⟨v,hv⟩ := orbit_point unit i pos ann cb
    obtain ⟨w,hw⟩ := neg v
    have pu := transport i u n a pos ca ann pann hu
    have pv := transport i v n b pos cb ann pann hv
    have pw : ρ w = -ρ v := neg_unique (by
      simpa only [total,add_zero] using rel [v,w] (by simp only [List.length_cons,List.length_nil];omega)
        (by simp only [total,hw,add_zero,add_neg]))
    have pair : s u + s w = dbl (mulN (s i) m) := by
      rw [hu,hw,hv,period_pair ann diff]
    rw [← pair,matchΦ,pu,pw,pv,period_pair pann diff]
  refine ⟨Φ,matchΦ,?_⟩
  intro i m n
  rw [← dbl_add,← mulN_add,evaluate,evaluate,evaluate,mulN_add,dbl_add]

end FiveSpots.Fourier.Inversion.Cyclic

/-!
Reversible powers preserve equality between two finite sums of roots of
unity. The proof uses the integer divisibility argument in Transfer on
both sides of the equality. It requires no field automorphism.
-/
namespace FiveSpots.Fourier.Inversion.Cyclic
open Gluing Gluing.Decomp Spectrum
variable {R A I : Type} [Ab A] [Coeff R] [OfNat R 1]
variable {n k : Nat}

theorem enumerate_powers {g : A} (pos : 0 < n) (hg : mulN g n = 0)
    (gen : ∀ a, mulN a n = 0 → ∃ j, a = mulN g j) :
    ∃ xs : List A, ∀ a, a ∈ xs ↔ mulN a n = 0 := by
  refine ⟨(List.range n).map (mulN g),?_⟩
  intro a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact scale_annihilator g _ hg
  · intro h
    obtain ⟨i,rfl⟩ := gen a h
    refine List.mem_map.mpr ⟨i%n,List.mem_range.mpr (Nat.mod_lt i pos),?_⟩
    calc
      _ = mulN g (i%n + n*(i/n)) := by rw [mulN_add,mulN_mul g n,hg,mulN_zero,add_zero]
      _ = _ := by rw [Nat.mod_add_div]

theorem bound_differences [Law R] (char : CharZero R) (xs vs : List R) :
    ∃ B, ∀ v, v ∈ vs → ∀ p : Nat, B < p →
      ∀ w, Transfer.Lattice xs w → mulN w p = v → v = 0 := by
  apply Transfer.uniform
  intro v
  by_cases z : v = 0
  · exact ⟨0,fun _ _ _ _ _ => z⟩
  obtain ⟨B,lim⟩ := Transfer.bound char xs v z
  exact ⟨B,fun p gt w hw eq => False.elim (lim p gt w hw eq)⟩

def evalWord (e : Encoding A R) (l : List Nat) (z : A) :=
  total (fun j => e.val (mulN z j)) l

theorem word_prime [Law R] (e : Encoding A R) {xs : List R}
    (closed : Transfer.Closed xs) (z : A) (mem : ∀ j, e.val (mulN z j) ∈ xs)
    (l : List Nat) {p : Nat} (hp : IsPrime p) :
    ∃ w, Combo xs w ∧ power (evalWord e l z) p =
      evalWord e l (mulN z p) + mulN w p := by
  have lift (j : Nat) : power (e.val (mulN z j)) p = e.val (mulN (mulN z p) j) := by
    rw [← power_enc,← mulN_mul,Nat.mul_comm,mulN_mul]
  unfold evalWord
  simpa only [lift] using Transfer.list_prime closed (fun j => e.val (mulN z j)) mem hp l

omit [OfNat R 1] in
theorem diff_equal (a b x y : R) (eq : a+x = b+y) : y + -x = a + -b := by
  calc
    _ = (b+y) + -b + -x := by rw [Ab.comm b,Ab.assoc y b (-b),add_neg,add_zero]
    _ = (a+x) + -b + -x := by rw [eq]
    _ = (a + -b) + (x + -x) := by ac_rfl
    _ = _ := by rw [add_neg,add_zero]

theorem word_transfer [Law R] (char : CharZero R) (e : Encoding A R)
    (pos : 0 < n) (co : Nat.Coprime k n) {g : A} (hg : mulN g n = 0)
    (gen : ∀ a, mulN a n = 0 → ∃ j, a = mulN g j)
    (l r : List Nat) (eq : evalWord e l g = evalWord e r g) :
    evalWord e l (mulN g k) = evalWord e r (mulN g k) := by
  obtain ⟨ys,cover⟩ := enumerate_powers pos hg gen
  let xs := ys.map e.val
  have mem (z : A) (hz : mulN z n = 0) : e.val z ∈ xs :=
    List.mem_map.mpr ⟨z,(cover _).mpr hz,rfl⟩
  have closed : Transfer.Closed xs := by
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    rw [← e.add]
    apply mem
    rw [mulN_sum,(cover _).mp hu,(cover _).mp hv,add_zero]
  let diff (z : A) := evalWord e l z + -evalWord e r z
  obtain ⟨B,lim⟩ := bound_differences char xs (ys.map diff)
  let P (z : A) := mulN z n = 0 ∧ evalWord e l z = evalWord e r z
  have step (z : A) (p : Nat) (hp : IsPrime p) (gt : B < p) (h : P z) :
      P (mulN z p) := by
    have ret := scale_annihilator _ p h.1
    refine ⟨ret,?_⟩
    apply add_eq_zero
    have inz : diff (mulN z p) ∈ ys.map diff :=
      List.mem_map.mpr ⟨_,(cover _).mpr ret,rfl⟩
    have ins (j : Nat) : e.val (mulN z j) ∈ xs := mem _ (scale_annihilator _ _ h.1)
    obtain ⟨x,hx,ex⟩ := word_prime e closed z ins l hp
    obtain ⟨y,hy,ey⟩ := word_prime e closed z ins r hp
    rw [h.2] at ex
    apply lim _ inz _ gt _ ((Transfer.embed hy).add (Transfer.embed hx).neg)
    rw [mulN_sum,mulN_neg]
    exact diff_equal _ _ _ _ (ex.symm.trans ey)
  exact (Transfer.by_primes P B step g ⟨hg,eq⟩ pos co hg).2

theorem repr_list (e : Encoding A R) {g : A} (f : I → A)
    (rep : ∀ x, ∃ j, f x = mulN g j) (l : List I) :
    ∃ w, ∀ m : Nat, evalWord e w (mulN g m) = total (fun x => e.val (mulN (f x) m)) l := by
  let j := fun x => Classical.choose (rep x)
  refine ⟨l.map j,?_⟩
  intro m
  unfold evalWord
  rw [total_map]
  apply congrArg (fun h => total h l)
  funext x
  have hx : f x = mulN g (j x) := Classical.choose_spec (rep x)
  rw [hx,← mulN_mul,← mulN_mul,Nat.mul_comm]

theorem sum_transfer [Law R] (char : CharZero R) (e : Encoding A R) (roots : Roots A)
    (pos : 0 < n) (co : Nat.Coprime k n)
    (f h : I → A) (hf : ∀ x, mulN (f x) n = 0) (hh : ∀ x, mulN (h x) n = 0)
    (l r : List I) (eq : total (fun x => e.val (f x)) l = total (fun x => e.val (h x)) r) :
    total (fun x => e.val (mulN (f x) k)) l = total (fun x => e.val (mulN (h x) k)) r := by
  obtain ⟨g,hg,gen⟩ := cyclic_torsion e roots n pos
  obtain ⟨u,hu⟩ := repr_list (g := g) e f (fun x => gen _ (hf x)) l
  obtain ⟨v,hv⟩ := repr_list (g := g) e h (fun x => gen _ (hh x)) r
  have base : evalWord e u g = evalWord e v g := by
    have H := hu 1
    have J := hv 1
    simp only [mulN,Ab.zero_add] at H J
    exact H.trans (eq.trans J.symm)
  rw [← hu,← hv]
  exact word_transfer char e pos co hg gen _ _ base

end FiveSpots.Fourier.Inversion.Cyclic

/-!
The equality between the two Fourier coefficients, including its phase
factor, consists entirely of sums of roots of unity at a common period.
-/
namespace FiveSpots.Fourier.Inversion.Cyclic
open Gluing Gluing.Decomp Spectrum
variable {R G Z : Type} [Ab G] [Ab Z] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {b c : Z → Bool} {C : Conjugation T}

theorem carry_ratio (B : Frame T) (roots : UnitRoots C)
    {ρ : Support T b → Circle C} (ratio : Ratios C b c ρ)
    (i j : Support T b) (n k : Nat) (pos : 0 < n) (co : Nat.Coprime k n)
    (hn : mulN (freq T b i) n = 0) (hr : mulN (ρ i) n = 0)
    (target : freq T b j = mulN (freq T b i) k) :
    ρ j = mulN (ρ i) k := by
  let y := freq T b i
  let e := encoding C
  let w := fun z => Classical.choose (lift_wave C y z)
  have hw (z : Z) (m : Nat) : e.val (mulN (w z) m) = T.wave (mulN y m) z := by
    have h : T.wave y z = e.val (w z) := Classical.choose_spec (lift_wave C y z)
    rw [power_enc,wave_power,h]
  have kill (z : Z) : mulN (w z) n = 0 := e.faithful _ (by
    rw [hw,show mulN y n = 0 from hn,T.trivial])
  let v := fun z => ρ i + w z
  have vk (z : Z) : mulN (v z) n = 0 := by
    unfold v
    rw [mulN_sum,kill,hr,add_zero]
  have ftc (m : Nat) :
      total (fun z => e.val (mulN (w z) m)) (T.sites.filter c) =
      T.ft (indicator c) (mulN y m) := by
    rw [occupied]
    simp only [hw]
  have ftb (m : Nat) :
      total (fun z => e.val (mulN (v z) m)) (T.sites.filter b) =
      T.ft (indicator b) (mulN y m) * e.val (mulN (ρ i) m) := by
    rw [occupied,Coeff.mul_comm,total_mul]
    simp only [v,mulN_sum,e.add,hw]
  have init : total (fun z => e.val (w z)) (T.sites.filter c) =
      total (fun z => e.val (v z)) (T.sites.filter b) := by
    have a := ftc 1
    have d := ftb 1
    simp only [mulN,Ab.zero_add] at a d
    exact a.trans ((ratio i).trans d.symm)
  have moved := sum_transfer B.char e (circle_roots C roots) pos co w v kill vk _ _ init
  have at_j : freq T b j = mulN y k := target
  rw [ftc,ftb,← at_j] at moved
  exact enc_inj e (Law.cancel j.property ((ratio j).symm.trans moved))

end FiveSpots.Fourier.Inversion.Cyclic

/-!
Assemble the four-term local character at every supported frequency,
then specialize the existing gluing and parity proofs to rank one.
-/
namespace FiveSpots.Fourier.Inversion.Cyclic
open Gluing Gluing.Decomp Spectrum
variable {R G Z : Type} [Ab G] [Ab Z] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {b c : Z → Bool} {C : Conjugation T}

/-- The four-term local rule itself is valid in all ranks. -/
theorem binary_local (B : Frame T) (roots : UnitRoots C)
    {ρ : Support T b → Circle C} (ratio : Ratios C b c ρ)
    (rel : Relations 4 (freq T b) ρ) :
    ∃ Φ, LocalRule (freq T b) ρ Φ :=
  local_four rel (Transfer.closed_support B b) (phase_torsion B C rel)
    (carry_ratio B roots ratio) ⟨B.F.elems,B.F.all⟩ (support_neg C b)

theorem four_from_frame (B : Frame T) (C : Conjugation T) (div : Division R)
    (roots : UnitRoots C) (bound : RankBound Z 1) (same : SameCounts T.sites 4 b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨ρ,ratio,rel⟩ := full_relations C div (by decide) same
  obtain ⟨Φ,loc⟩ := binary_local B roots ratio rel
  let s := freq T b
  let e := encoding C
  have rt := circle_roots C roots
  obtain ⟨L,gs,_,span,⟨blocks⟩,ps,size,basis⟩ :=
    prepare T e rt ⟨_,B.cover⟩ bound (lift_wave C) B.spectral s
  have coord := L.coordinates s
  have closed := L.closed s (orbit_of_closed (Transfer.closed_support B b) L.E)
  have odd := L.odd
  obtain ⟨neg,cover⟩ := closed_pairs coord closed (by omega) (L.kp s) (L.ko s)
  obtain ⟨δ,glob⟩ := global_of_local (r := 1) (Φ := Φ) rel neg loc cover blocks
    L.E.pos L.E.kill span rt
  let D := L.data s
  let S := glob.shift (unique_minus e) D
  have coord' : Coordinates (signed D s ρ δ) s :=
    ⟨coord.inc,coord.zero,coord.add,coord.repr⟩
  have closed' : Closed (signed D s ρ δ) (2^(L.n+1)*L.M) := closed
  obtain ⟨χ,sg,al⟩ := (signed D s ρ δ).parity_from_units size basis odd
    (L.kp s) (L.ko s) (L.gen s) (S.orbit coord' neg closed') (S.tests coord' rel)
  exact finish B C roots (common_support C (pairs_of_counts same (by decide))) ratio L glob sg al

theorem four_from_scalars (K : Scalars R) (L : Listing Z)
    (bound : RankBound Z 1) (same : SameCounts L.elems 4 b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨B⟩ := make_frame (Dual.system L K.char (Phase.enc K)) L.nd L.all K.char
    (Dual.spatial L K.char (Phase.enc K) (Phase.roots K) (Phase.rich K))
    (Dual.spectral L K.char (Phase.enc K)) (conjugation L K) K.roots
  exact four_from_frame B (conjugation L K) K.div K.roots bound same

theorem positive_from_scalars (K : Scalars R) (L : Listing Z) {r : Nat}
    (rank : 1 ≤ r) (bound : RankBound Z r)
    (same : SameCounts L.elems (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  by_cases one : r = 1
  · subst r
    exact four_from_scalars K L bound same
  · exact upper_from_scalars K L (by omega) bound same

end FiveSpots.Fourier.Inversion.Cyclic

/-! Product-sum data for natural-valued signals, including values 0, 1, 2.
Only when converting a Fourier coefficient to a wave sum is each site
repeated according to its value. Each offset in a reading contributes
its own factor, including coincident offsets. -/
namespace FiveSpots.Fourier.Inversion.Three
open Gluing Gluing.Decomp Spectrum
variable {Z G R : Type} [Ab Z] [Ab G] [Coeff R] [OfNat R 1]
variable {T : System Z G R} {b c : Z → Nat} {K : Nat}

def valFn (b : Z → Nat) (x : Z) : R := mulN (1 : R) (b x)

def reads (b : Z → Nat) (x : Z) : List Z → Nat
  | [] => 1
  | t :: ts => b (x+t) * reads b x ts

def count (sites : List Z) (b : Z → Nat) (ts : List Z) : Nat :=
  (sites.map (fun x => reads b x ts)).sum

def SameData (sites : List Z) (K : Nat) (b c : Z → Nat) : Prop :=
  ∀ ts : List Z, 1 ≤ ts.length → ts.length ≤ K → count sites b ts = count sites c ts

def Support (T : System Z G R) (b : Z → Nat) :=
  {y : G // T.ft (valFn b) y ≠ 0}

def freq (T : System Z G R) (b : Z → Nat) (i : Support T b) : G := i.val

def multisetSites (sites : List Z) (b : Z → Nat) : List Z :=
  sites.flatMap (fun x => List.replicate (b x) x)

variable [Law R]

theorem times_one (n : Nat) (v : R) : mulN (1:R) n * v = mulN v n := by
  induction n with
  | zero => exact mul_zero_left v
  | succ n ih => rw [mulN,Coeff.distrib,ih,Law.one,mulN]

theorem embed_reading (b : Z → Nat) (x : Z) (ts : List Z) :
    readings (valFn b) x ts = mulN (1:R) (reads b x ts) := by
  induction ts with
  | nil => exact (Ab.zero_add (1:R)).symm
  | cons t ts ih =>
    change valFn b (x+t) * readings (valFn b) x ts = _
    rw [ih,valFn,times_one,reads,← mulN_mul,Nat.mul_comm]

theorem natural_count (T : System Z G R) (b : Z → Nat) (ts : List Z) :
    T.deck (valFn b) ts = mulN (1:R) (count T.sites b ts) := by
  unfold System.deck count
  induction T.sites with
  | nil => rfl
  | cons x xs ih =>
    rw [total,embed_reading,ih,List.map_cons,List.sum_cons,mulN_add]

theorem to_data (T : System Z G R) (same : SameData T.sites K b c) :
    T.EqualData K (valFn b) (valFn c) := by
  intro ts lo hi
  rw [natural_count,natural_count,same ts lo hi]

omit [Ab Z] [OfNat R 1] [Law R] in
theorem repeated_wave (f : Z → R) (x : Z) (n : Nat) :
    total f (List.replicate n x) = mulN (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,total,ih,mulN,Ab.comm]

theorem repeated_sites (T : System Z G R) (b : Z → Nat) (y : G) :
    T.ft (valFn b) y = total (T.wave y) (multisetSites T.sites b) := by
  unfold System.ft multisetSites
  induction T.sites with
  | nil => rfl
  | cons x xs ih =>
    rw [total,valFn,times_one,ih,List.flatMap_cons,total_append,repeated_wave]

theorem natural_reflected (C : Conjugation T) (b : Z → Nat) (y : G) :
    C.bar (T.ft (valFn b) y) = T.ft (valFn b) (-y) := by
  rw [repeated_sites,repeated_sites]
  induction multisetSites T.sites b with
  | nil => exact C.zero
  | cons x xs ih => rw [total,total,C.add,C.wave,ih]

theorem weighted_support (B : Frame T) (b : Z → Nat) : UnitClosed (freq T b) := by
  intro i k a rev
  have nz : T.ft (valFn b) (mulN (freq T b i) k) ≠ 0 := by
    rcases reverse_period rev with z | id | ⟨n,pos,co,ann⟩
    · rw [z,mulN_zero,← z]; exact i.property
    · rw [id,mulN,mulN,Ab.zero_add];exact i.property
    · intro bad
      rw [repeated_sites] at bad
      have h := Transfer.zero_transfer B _ pos co ann bad
      rw [rev,← repeated_sites] at h
      exact i.property h
  exact ⟨⟨_,nz⟩,rfl⟩

theorem data_inputs (B : Frame T) (C : Conjugation T) (div : Division R)
    {b c : Z → Nat} {K : Nat} (two : 2 ≤ K) (same : SameData T.sites K b c) :
    (∀ y, T.ft (valFn b) y ≠ 0 ↔ T.ft (valFn c) y ≠ 0) ∧ UnitClosed (freq T b) ∧
    ∃ ρ : Support T b → Circle C,
      (∀ i, T.ft (valFn c) (freq T b i) = T.ft (valFn b) (freq T b i) * (ρ i).val) ∧
      Relations K (freq T b) ρ := by
  have eq := to_data T same
  have squares (y : G) : normSq C (T.ft (valFn b) y) = normSq C (T.ft (valFn c) y) := by
    have h := T.zero_sum_products eq (fun z : G => z) [y,-y] two (by simp [total])
    rw [normSq,normSq,natural_reflected,natural_reflected]
    simpa only [prod,System.right_one] using h
  have common (y : G) : T.ft (valFn b) y ≠ 0 ↔ T.ft (valFn c) y ≠ 0 := by
    rw [Ne,Ne,← square_zero C,← square_zero C (T.ft (valFn c) y),squares]
  have quotient (i : Support T b) : ∃ q : Circle C,
      T.ft (valFn c) (freq T b i) = T.ft (valFn b) (freq T b i) * q.val := by
    let x := T.ft (valFn b) (freq T b i)
    let y := T.ft (valFn c) (freq T b i)
    have nonzero : x ≠ 0 := i.property
    obtain ⟨z,hz⟩ := div x y nonzero
    have nz : normSq C x ≠ 0 := fun h => nonzero ((square_zero C x).mp h)
    have mag : normSq C x = normSq C y := squares _
    have good : normSq C z = 1 := by
      apply Law.cancel nz
      rw [← norm_mul,hz,System.right_one,mag]
    exact ⟨⟨z,good⟩,hz.symm⟩
  let ρ := fun i => Classical.choose (quotient i)
  have ratio (i : Support T b) :
      T.ft (valFn c) (freq T b i) = T.ft (valFn b) (freq T b i) * (ρ i).val :=
    Classical.choose_spec (quotient i)
  exact ⟨common,weighted_support B b,ρ,ratio,T.phase_relations eq (freq T b)
    ρ (encoding C) (fun i => i.property) ratio⟩

end FiveSpots.Fourier.Inversion.Three

/-!
On each supported cyclic direction, even multiples have a simultaneous
two-term representation in frequency and phase. An odd multiple uses
the same pair together with one copy of the original support element.
-/
namespace FiveSpots.Fourier.Inversion.Three
open Gluing Gluing.Decomp Spectrum
variable {G I A : Type} [Ab G] [Ab A] {s : I → G} {ρ : I → A} {r : Nat}

theorem doubled_piece (f : I → G) (i : I) (m : Nat) :
    mulN (piece f 1 i) m = mulN (f i) (2*m) := by
  simp only [piece,mulN,Ab.zero_add,mulN_sum,Nat.two_mul,mulN_add,dbl]

theorem pack_three (rel : Relations (3*r+3) s ρ) (rank : 1 ≤ r)
    (_unit : UnitClosed s) (_fin : FiniteList G) (neg : Opposites s) (cover : PairCover s) :
    ∀ (i : I) (n : Nat), ∃ w : List I, w.length ≤ 3 ∧
      total s w = mulN (s i) n ∧ total ρ w = mulN (ρ i) n := by
  obtain ⟨Φ,h⟩ := rel.local_doubles (by omega) neg cover
  have rule : LocalRule s ρ Φ := h
  intro i n
  obtain ⟨w,len,sw,rw'⟩ := rule.pack cover 1 i (n/2)
  rw [doubled_piece] at sw rw'
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · have eq : 2*(n/2) = n := by omega
    rw [eq] at sw rw'
    exact ⟨w,by omega,sw,rw'⟩
  · have eq : 2*(n/2)+1 = n := by omega
    refine ⟨i::w,by simp only [List.length_cons];omega,?_,?_⟩
    · rw [total,sw,Ab.comm]
      exact congrArg (mulN (s i)) eq
    · rw [total,rw',Ab.comm]
      exact congrArg (mulN (ρ i)) eq

end FiveSpots.Fourier.Inversion.Three

/-!
Gluing for the natural-valued bound. Three letters suffice for arbitrary
multiples. This lets the proof operate on the entire support subgroup.
-/
namespace FiveSpots.Fourier.Inversion.Three
open Gluing Gluing.Decomp Spectrum
variable {I G A : Type} [Ab G] [Ab A] {s : I → G} {ρ : I → A} {r : Nat}
variable {js : List I} {x : G} {y : A} {k : Nat}

def Short (s : I → G) (ρ : I → A) := ∀ i m, ∃ w : List I, w.length ≤ 3 ∧
    total s w = mulN (s i) m ∧ total ρ w = mulN (ρ i) m

def project (s : I → G) (k : Nat) (i : I) := mulN (s i) k

theorem joint_word (pack : Short s ρ) (h : Joint (project s k) (project ρ k) js x y) :
    ∃ w : List I, w.length ≤ 3*js.length ∧ total s w = x ∧ total ρ w = y := by
  induction js generalizing x y with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],Nat.le_refl _,rfl,rfl⟩
  | cons i js ih =>
    obtain ⟨n,a,b,hab,rfl,rfl⟩ := h
    obtain ⟨w,hw,hx,hy⟩ := ih hab
    obtain ⟨v,hv,hp,hq⟩ := pack i (k*n)
    refine ⟨v++w,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons];omega
    · rw [total_append,hp,hx,mulN_mul];rfl
    · rw [total_append,hq,hy,mulN_mul];rfl

theorem primary_sound (rel : Relations (3*r+3) s ρ) (neg : Opposites s)
    (pack : Short s ρ) (size : js.length ≤ r)
    (span : ∀ i, Combo (js.map (project s k)) (project s k i))
    (w : List I) (hz : total (project s k) w = 0) : total (project ρ k) w = 0 := by
  have each (i : I) : Joint (project s k) (project ρ k) js (project s k i) (project ρ k i) := by
    obtain ⟨b,hb⟩ := lift_combo (project ρ k) (span i)
    obtain ⟨u,hu,hx,hy⟩ := joint_word pack hb
    obtain ⟨v,hv,hp,hq⟩ := pack i k
    have eq := rel.compare (by omega) neg u v (by omega) (hx.trans hp.symm)
    rw [hy,hq] at eq
    rw [eq] at hb
    exact hb
  have collect (l : List I) :
      Joint (project s k) (project ρ k) js (total (project s k) l) (total (project ρ k) l) := by
    induction l with
    | nil => exact Joint.zero _ _ _
    | cons i l ih => exact (each i).add ih
  obtain ⟨v,hv,hp,hq⟩ := joint_word pack (collect w)
  exact hq.symm.trans (rel v (by omega) (hp.trans hz))

theorem rebuild_phase (rel : Relations (3*r+3) s ρ) (rank : 1 ≤ r)
    (neg : Opposites s) (pack : Short s ρ) (i : I) (ks : List Nat)
    (rebuild : total (fun m => project s m i) ks = s i) :
    total (fun m => project ρ m i) ks = ρ i := by
  have sums (ls : List Nat) : ∃ n,
      total (fun m => project s m i) ls = mulN (s i) n ∧
      total (fun m => project ρ m i) ls = mulN (ρ i) n := by
    induction ls with
    | nil => exact ⟨0,rfl,rfl⟩
    | cons m ls ih =>
      obtain ⟨n,hx,hy⟩ := ih
      exact ⟨m+n,by rw [total,hx,mulN_add];rfl,by rw [total,hy,mulN_add];rfl⟩
  obtain ⟨n,hx,hy⟩ := sums ks
  obtain ⟨w,len,hw,hp⟩ := pack i n
  have eq := rel.compare (by omega) neg w [i] (by simp only [List.length_cons,List.length_nil];omega)
    (by rw [hw,← hx,rebuild,total,total,add_zero])
  rw [hy,← hp,eq,total,total,add_zero]

theorem all_relations {gs : List G} (rel : Relations (3*r+3) s ρ) (rank : 1 ≤ r)
    (neg : Opposites s) (pack : Short s ρ) (E : Period G)
    (size : gs.length ≤ r) (span : ∀ x, Combo gs x)
    (w : List I) (hz : total s w = 0) : total ρ w = 0 := by
  obtain ⟨ks,rebuild,good⟩ := primary_keys (G := G) E.pos
  have part (k : Nat) (hk : k ∈ ks) : total (project ρ k) w = 0 := by
    obtain ⟨p,a,hp,ann⟩ := good k hk
    obtain ⟨l,sz,gen⟩ := select_image E.pos E.kill size span hp k (fun x => ann x (E.kill x)) s
    refine primary_sound (k := k) rel neg pack sz gen w ?_
    unfold project
    rw [total_scale,hz,mulN_zero]
  have collect (ls : List Nat) (sub : ∀ k, k ∈ ls → k ∈ ks) :
      total (fun k => total (project ρ k) w) ls = 0 := by
    induction ls with
    | nil => rfl
    | cons k ls ih =>
      rw [total,part k (sub k (by simp)),Ab.zero_add]
      exact ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
  have point : ρ = (fun i => total (fun k => project ρ k i) ks) :=
    funext (fun i => (rebuild_phase rel rank neg pack i ks (rebuild (s i) (E.kill _))).symm)
  rw [point,Gluing.swap (project ρ)]
  exact collect _ (fun _ h => h)

theorem glue {gs : List G} (rel : Relations (3*r+3) s ρ) (rank : 1 ≤ r)
    (neg : Opposites s) (pack : Short s ρ) (E : Period G)
    (size : gs.length ≤ r) (span : ∀ x, Combo gs x) (roots : Roots A) :
    ∃ δ : G → A, δ 0 = 0 ∧ (∀ u v, δ (u+v) = δ u + δ v) ∧ ∀ i, δ (s i) = ρ i := by
  let H := fun x a => ∃ w : List I, total s w = x ∧ total ρ w = a
  have ok : Partial H := by
    refine ⟨⟨[],rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨w,rfl,rfl⟩ ⟨v,rfl,rfl⟩
      exact ⟨w++v,total_append _ _ _,total_append _ _ _⟩
    · rintro _ ⟨w,hz,rfl⟩
      exact all_relations rel rank neg pack E size span w hz
  obtain ⟨δ,zero,add,agree⟩ := ok.extend E.pos E.kill roots span
  exact ⟨δ,zero,add,fun i => agree _ _ ⟨[i],by simp [total],by simp [total]⟩⟩

end FiveSpots.Fourier.Inversion.Three

/-!
A direct proof for arbitrary natural signals. Every datum is a sum of
products with repeated factors retained. No external bound is assumed.
-/
namespace FiveSpots.Fourier.Inversion.Three
open Gluing Gluing.Decomp Spectrum
variable {G Z R : Type} [Ab G] [Ab Z] [Coeff R] [OfNat R 1] [Law R]
variable {T : System Z G R} {b c : Z → Nat} {r : Nat}

theorem natural_from_frame (B : Frame T) (C : Conjugation T) (div : Division R)
    (roots : UnitRoots C) (rank : 1 ≤ r) (bound : RankBound Z r)
    (same : SameData T.sites (3*r+3) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨common,unit,ρ,ratio,rel⟩ := data_inputs B C div (by omega) same
  let s := freq T b
  have rt := circle_roots C roots
  obtain ⟨L,gs,size,span,_,_⟩ :=
    prepare T (encoding C) rt ⟨_,B.cover⟩ bound (lift_wave C) B.spectral s
  have closed := L.closed s (orbit_of_closed unit L.E)
  have odd := L.odd
  obtain ⟨neg,cover⟩ := closed_pairs (L.coordinates s) closed (by omega) (L.kp s) (L.ko s)
  have pack := pack_three rel rank unit ⟨B.F.elems,B.F.all⟩ neg cover
  obtain ⟨δ,z,add,agree⟩ := glue rel rank neg pack L.E size span rt
  obtain ⟨t,ht⟩ := B.realize (fun y => (δ y).val) (by rw [z];rfl)
    (fun u v => by rw [add];rfl)
  have ft (y : G) : T.ft (valFn c) y = T.wave y t * T.ft (valFn b) y := by
    by_cases h : T.ft (valFn b) y = 0
    · have g : T.ft (valFn c) y = 0 := Classical.byContradiction (fun ne => (common _).mpr ne h)
      rw [g,h,Coeff.mul_comm,mul_zero_left]
    · let i : Support T b := ⟨y,h⟩
      change T.ft (valFn c) (s i) = T.wave (s i) t * T.ft (valFn b) (s i)
      rw [ht,agree,Coeff.mul_comm]
      exact ratio i
  have spatial : (valFn c : Z → R) = fun u => valFn b (-t+u) := by
    apply B.inject
    intro y
    rw [ft,← neg_neg t,← T.shift,System.ft,neg_neg]
    apply congrArg (fun h => total h T.sites)
    funext x
    exact Coeff.mul_comm (T.wave y x) (valFn b (-t+x))
  refine ⟨t,?_⟩
  intro x
  have eq := congrFun spatial (t+x)
  change valFn c (t+x) = (valFn b (-t+(t+x)) : R) at eq
  rw [← Ab.assoc,Ab.neg_add,Ab.zero_add] at eq
  exact B.char _ _ eq.symm

theorem natural_from_scalars (K : Scalars R) (L : Listing Z) (rank : 1 ≤ r)
    (bound : RankBound Z r) (same : SameData L.elems (3*r+3) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨B⟩ := make_frame (Dual.system L K.char (Phase.enc K)) L.nd L.all K.char
    (Dual.spatial L K.char (Phase.enc K) (Phase.roots K) (Phase.rich K))
    (Dual.spectral L K.char (Phase.enc K)) (conjugation L K) K.roots
  exact natural_from_frame B (conjugation L K) K.div K.roots rank bound same

end FiveSpots.Fourier.Inversion.Three

/-!
Five-Spots v1.0 lower bounds, integer sums in the channel model.
The argument uses uncentred weights, independent private residues
and a prescribed XOR of the bits. No division or averaging is required.
-/

namespace FiveSpots.Lower

variable {A B : Type}

def summed (f : A → Int) : List A → Int
  | [] => 0
  | x::xs => f x + summed f xs

def prod (f : A → Int) : List A → Int
  | [] => 1
  | x::xs => f x * prod f xs

theorem sum_append (f : A → Int) (xs ys : List A) :
    summed f (xs ++ ys) = summed f xs + summed f ys := by
  induction xs with
  | nil => simp [summed]
  | cons x xs ih => rw [List.cons_append,summed,ih,summed,Int.add_assoc]

theorem sum_mul (f : A → Int) (s : Int) (xs : List A) :
    summed (fun x => s * f x) xs = s * summed f xs := by
  induction xs with
  | nil => simp [summed]
  | cons x xs ih => rw [summed,ih,summed,Int.mul_add]

theorem sum_sub (f g : A → Int) (xs : List A) :
    summed (fun x => f x - g x) xs = summed f xs - summed g xs := by
  induction xs with
  | nil => simp [summed]
  | cons x xs ih => rw [summed,ih,summed,summed];omega

theorem sum_congr (f g : A → Int) (xs : List A) (eq : ∀ x, x ∈ xs → f x = g x) :
    summed f xs = summed g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [summed,summed,eq x (by simp),ih (fun y h => eq y (List.mem_cons_of_mem x h))]

/-- A channel has one private residue with q possible values and an ordered
list of tests. Repeated tests are allowed. -/
structure Channel (A : Type) where
  q : Nat
  tests : List A

abbrev Reader (A : Type) := A → Bool → Nat → Int
abbrev Point := List (Bool × Nat)

def atPoint (eval : Reader A) (c : Channel A) (b : Bool) (u : Nat) :=
  prod (fun t => eval t b u) c.tests

def weight (eval : Reader A) (c : Channel A) (b : Bool) :=
  summed (atPoint eval c b) (List.range c.q)

def attach (b : Bool) (us : List Nat) (ys : List Point) : List Point :=
  us.flatMap fun u => ys.map fun y => (b,u)::y

/-- Choose all bit vectors of prescribed parity and all private residues.
Each list entry pairs one bit with that channel's residue. -/
def positions : List (Channel A) → Bool → List Point
  | [], false => [[]]
  | [], true => []
  | c::cs, p => attach false (List.range c.q) (positions cs p) ++
                 attach true (List.range c.q) (positions cs (!p))

def signal (eval : Reader A) : List (Channel A) → Point → Int
  | [], [] => 1
  | c::cs, (b,u)::y => atPoint eval c b u * signal eval cs y
  | _, _ => 0

def count (eval : Reader A) (cs : List (Channel A)) (p : Bool) :=
  summed (signal eval cs) (positions cs p)

theorem attached_sum (eval : Reader A) (c : Channel A) (cs : List (Channel A))
    (b : Bool) (us : List Nat) (ys : List Point) :
    summed (signal eval (c::cs)) (attach b us ys) =
      summed (atPoint eval c b) us * summed (signal eval cs) ys := by
  have one (u : Nat) :
      summed (signal eval (c::cs)) (ys.map (fun y => (b,u)::y)) =
        atPoint eval c b u * summed (signal eval cs) ys := by
    induction ys with
    | nil => simp [summed]
    | cons y ys ih => rw [List.map_cons,summed,signal,ih,summed,Int.mul_add]
  unfold attach
  induction us with
  | nil => simp [summed]
  | cons u us ih => rw [List.flatMap_cons,sum_append,one,ih,summed,Int.add_mul]

theorem count_step (eval : Reader A) (c : Channel A) (cs : List (Channel A)) (p : Bool) :
    count eval (c::cs) p = weight eval c false * count eval cs p +
      weight eval c true * count eval cs (!p) := by
  unfold count weight
  rw [positions,sum_append,attached_sum,attached_sum]

def gap (eval : Reader A) (c : Channel A) :=
  weight eval c false - weight eval c true

/-- The full difference between the two parity classes factors exactly. -/
theorem parity_gap (eval : Reader A) (cs : List (Channel A)) :
    count eval cs false - count eval cs true = prod (gap eval) cs := by
  induction cs with
  | nil => simp [count,signal,positions,summed,prod]
  | cons c cs ih =>
    rw [count_step,count_step,prod,gap,← ih,Int.sub_mul,Int.mul_sub,Int.mul_sub]
    simp only [Bool.not_false,Bool.not_true]
    omega

theorem invisible (eval : Reader A) (cs : List (Channel A))
    (c : Channel A) (hc : c ∈ cs) (eq : weight eval c false = weight eval c true) :
    count eval cs false = count eval cs true := by
  apply Int.sub_eq_zero.mp
  rw [parity_gap]
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    rw [prod]
    rcases List.mem_cons.mp hc with rfl | h
    · rw [gap,eq,Int.sub_self,Int.zero_mul]
    · rw [ih h,Int.mul_zero]

def cost : List (Channel A) → Nat
  | [] => 0
  | c::cs => c.tests.length + cost cs

theorem cheap_channel (cs : List (Channel A)) (k : Nat)
    (small : cost cs < k * cs.length) : ∃ c, c ∈ cs ∧ c.tests.length < k := by
  induction cs with
  | nil => simp [cost] at small
  | cons c cs ih =>
    by_cases cheap : c.tests.length < k
    · exact ⟨c,by simp,cheap⟩
    rw [cost,List.length_cons,Nat.mul_succ] at small
    obtain ⟨d,hd,lt⟩ := ih (by omega)
    exact ⟨d,List.mem_cons_of_mem _ hd,lt⟩

/-- The indicator of a single private residue. -/
def delta (i u : Nat) : Int := if u=i then 1 else 0

theorem summed_delta (q i : Nat) : summed (delta i) (List.range q) =
    if i < q then 1 else 0 := by
  induction q with
  | zero => simp [summed]
  | succ q ih =>
    rw [List.range_succ,sum_append,ih,summed,summed,delta]
    split <;> split <;> split <;> omega

abbrev Target := Bool → Nat

def binary (t : Target) (b : Bool) (u : Nat) : Int := delta (t b) u

def binary_ok (c : Channel Target) :=
  ∀ t, t ∈ c.tests → ∀ b, t b < c.q

theorem binary_light (c : Channel Target) (ok : binary_ok c) (lt : c.tests.length < 2) :
    weight binary c false = weight binary c true := by
  obtain ⟨q,ts⟩ := c
  match ts with
  | [] => rfl
  | [t] =>
    have hf := ok t (by simp) false
    have ht := ok t (by simp) true
    change t false < q at hf
    change t true < q at ht
    have eq (b : Bool) : atPoint binary ⟨q,[t]⟩ b = delta (t b) := by
      funext u
      simp only [atPoint,prod,binary,Int.mul_one]
    rw [weight,weight,eq,eq,summed_delta,summed_delta]
    exact (ite_eq_left hf).trans (ite_eq_left ht).symm
  | _::_::_ => simp only [List.length_cons] at lt; omega

theorem binary_short (cs : List (Channel Target)) (ok : ∀ c, c ∈ cs → binary_ok c)
    (lt : cost cs < 2*cs.length) : count binary cs false = count binary cs true := by
  obtain ⟨c,hc,h⟩ := cheap_channel cs 2 lt
  exact invisible binary cs c hc (binary_light c (ok c hc) h)

/-- After a shift and possible sign reversal, each centred private reading
is the difference of two indicators, with sign controlled by the bit. -/
structure Tap where
  pos : Nat
  neg : Nat

def tap (t : Tap) (u : Nat) := delta t.pos u - delta t.neg u

def ternary (t : Tap) (b : Bool) (u : Nat) : Int :=
  if b then 1 - tap t u else 1 + tap t u

def ternary_ok (c : Channel Tap) := ∀ t, t ∈ c.tests → t.pos < c.q ∧ t.neg < c.q

theorem tap_zero (q : Nat) (t : Tap) (h : t.pos < q ∧ t.neg < q) :
    summed (tap t) (List.range q) = 0 := by
  unfold tap
  rw [sum_sub,summed_delta,summed_delta,ite_eq_left h.1,ite_eq_left h.2,Int.sub_self]

theorem one_test (q : Nat) (t : Tap) (h : t.pos < q ∧ t.neg < q) :
    weight ternary ⟨q,[t]⟩ false = weight ternary ⟨q,[t]⟩ true := by
  apply Int.sub_eq_zero.mp
  unfold weight
  rw [← sum_sub]
  have f : (fun u => atPoint ternary ⟨q,[t]⟩ false u - atPoint ternary ⟨q,[t]⟩ true u)
      = fun u => 2 * tap t u := by
    funext u
    simp only [atPoint,prod,ternary,Bool.false_eq_true,ite_false,ite_true,Int.mul_one]
    omega
  rw [f,sum_mul,tap_zero q t h,Int.mul_zero]

theorem two_tests (q : Nat) (t s : Tap) (h : t.pos < q ∧ t.neg < q)
    (g : s.pos < q ∧ s.neg < q) :
    weight ternary ⟨q,[t,s]⟩ false = weight ternary ⟨q,[t,s]⟩ true := by
  apply Int.sub_eq_zero.mp
  unfold weight
  rw [← sum_sub]
  have f : (fun u => atPoint ternary ⟨q,[t,s]⟩ false u - atPoint ternary ⟨q,[t,s]⟩ true u)
      = fun u => 2 * (tap t u - (-1) * tap s u) := by
    funext u
    simp only [atPoint,prod,ternary,Bool.false_eq_true,ite_false,ite_true,Int.mul_one,
      Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.one_mul]
    omega
  rw [f,sum_mul,sum_sub,sum_mul,tap_zero q t h,tap_zero q s g]
  rfl

theorem ternary_light (c : Channel Tap) (ok : ternary_ok c) (lt : c.tests.length < 3) :
    weight ternary c false = weight ternary c true := by
  obtain ⟨q,ts⟩ := c
  match ts with
  | [] => rfl
  | [t] => exact one_test q t (ok t (by simp))
  | [t,s] => exact two_tests q t s (ok t (by simp)) (ok s (by simp))
  | _::_::_::_ => simp only [List.length_cons] at lt; omega

theorem ternary_short (cs : List (Channel Tap)) (ok : ∀ c, c ∈ cs → ternary_ok c)
    (lt : cost cs < 3*cs.length) : count ternary cs false = count ternary cs true := by
  obtain ⟨c,hc,h⟩ := cheap_channel cs 3 lt
  exact invisible ternary cs c hc (ternary_light c (ok c hc) h)

/-- The special selector row has r channels of size three and one of size five. -/
def special (f : Nat → Channel A) (r : Nat) : List (Channel A) :=
  List.replicate r (f 3) ++ [f 5]

def pair (q : Nat) : Channel Target := ⟨q,[fun _ => 0, fun b => if b then 1 else 0]⟩
def triple (q : Nat) : Channel Tap := ⟨q,[⟨0,1⟩,⟨0,1⟩,⟨q-1,0⟩]⟩

theorem special_gap (eval : Reader A) (f : Nat → Channel A) (d : Int)
    (three : gap eval (f 3) = d) (five : gap eval (f 5) = d) (r : Nat) :
    count eval (special f r) false - count eval (special f r) true = d^(r+1) := by
  rw [parity_gap]
  induction r with
  | zero =>
    change gap eval (f 5) * 1 = d^1
    rw [five,Int.mul_one,Int.pow_one]
  | succ r ih =>
    have eq : special f (r+1) = f 3 :: special f r := by rw [special,List.replicate_succ];rfl
    rw [eq,prod,three,ih,Int.pow_succ d (r+1),Int.mul_comm]

theorem special_cost (f : Nat → Channel A) (k : Nat)
    (three : (f 3).tests.length = k) (five : (f 5).tests.length = k) (r : Nat) :
    cost (special f r) = k*(r+1) := by
  induction r with
  | zero =>
    change (f 5).tests.length + 0 = k*1
    rw [five,Nat.mul_one,Nat.add_zero]
  | succ r ih =>
    have eq : special f (r+1) = f 3 :: special f r := by rw [special,List.replicate_succ];rfl
    rw [eq,cost,three,ih,Nat.mul_succ k (r+1),Nat.add_comm]

theorem binary_witness (r : Nat) :
    cost (special pair r) = 2*(r+1) ∧ count binary (special pair r) false = 1 ∧
    count binary (special pair r) true = 0 := by
  refine ⟨special_cost pair 2 rfl rfl r,?_⟩
  induction r with
  | zero => decide
  | succ r ih =>
    have eq : special pair (r+1) = pair 3 :: special pair r := by rw [special,List.replicate_succ];rfl
    rw [eq,count_step,count_step]
    simp only [Bool.not_false,Bool.not_true,ih.1,ih.2]
    decide

theorem ternary_witness (r : Nat) :
    cost (special triple r) = 3*(r+1) ∧
    count ternary (special triple r) false - count ternary (special triple r) true =
      (-2 : Int)^(r+1) := by
  exact ⟨special_cost triple 3 rfl rfl r,special_gap ternary triple (-2) (by decide) (by decide) r⟩

/-- At a fixed selector origin, an offset reads at most one channel.
An inactive binary selector kills the row. An inactive three-valued
selector contributes one, so the corresponding test can be omitted. -/
def put (a : A) : Nat → List (Channel A) → List (Channel A)
  | _, [] => []
  | 0, c::cs => ⟨c.q,a::c.tests⟩ :: cs
  | n+1,c::cs => c :: put a n cs

theorem put_cost (a : A) (n : Nat) (cs : List (Channel A)) :
    (put a n cs).length = cs.length ∧ cost (put a n cs) ≤ cost cs + 1 := by
  induction cs generalizing n with
  | nil => simp [put,cost]
  | cons c cs ih =>
    cases n with
    | zero =>
      simp only [put,cost,List.length_cons]
      exact ⟨True.intro,by omega⟩
    | succ n =>
      obtain ⟨e,h⟩ := ih n
      simp only [put,cost,List.length_cons,e]
      exact ⟨True.intro,by omega⟩

def assign (route : B → Option (Nat × A)) (base : List (Channel A)) :
    List B → List (Channel A)
  | [] => base
  | t::ts =>
    match route t with
    | none => assign route base ts
    | some (n,a) => put a n (assign route base ts)

theorem assigned_cost (route : B → Option (Nat × A)) (base : List (Channel A))
    (ts : List B) : (assign route base ts).length = base.length ∧
    cost (assign route base ts) ≤ cost base + ts.length := by
  induction ts with
  | nil => simp [assign]
  | cons t ts ih =>
    rw [assign,List.length_cons]
    cases ht : route t with
    | none => exact ⟨ih.1,by change cost (assign route base ts) ≤ _;omega⟩
    | some d =>
      obtain ⟨n,a⟩ := d
      obtain ⟨e,h⟩ := put_cost a n (assign route base ts)
      exact ⟨e.trans ih.1,Nat.le_trans h (Nat.succ_le_succ ih.2)⟩

def initial (A : Type) (r : Nat) : List (Channel A) :=
  special (fun q => ⟨q,[]⟩) r

theorem assigned (route : B → Option (Nat × A)) (ts : List B) (r : Nat) :
    (assign route (initial A r) ts).length = r+1 ∧
    cost (assign route (initial A r) ts) ≤ ts.length := by
  obtain ⟨e,h⟩ := assigned_cost route (initial A r) ts
  have zero : cost (initial A r) = 0 := by
    rw [initial,special_cost _ 0 rfl rfl,Nat.zero_mul]
  refine ⟨?_,by omega⟩
  rw [e,initial,special,List.length_append,List.length_replicate]
  rfl

def deck (eval : Reader A) (L r : Nat) (route : Nat → B → Option (Nat × A))
    (mask : Nat → Int) (ts : List B) (p : Bool) :=
  summed (fun s => mask s * count eval (assign (route s) (initial A r) ts) p) (List.range L)

/-- Arbitrary offsets may be routed differently at every selector origin.
The mask handles any factor independent of the parity and the other coordinates. -/
theorem binary_deck (L r : Nat) (route : Nat → B → Option (Nat × Target))
    (mask : Nat → Int) (ts : List B)
    (ok : ∀ s, s < L → ∀ c, c ∈ assign (route s) (initial Target r) ts → binary_ok c)
    (lt : ts.length < 2*(r+1)) :
    deck binary L r route mask ts false = deck binary L r route mask ts true := by
  apply sum_congr
  intro s hs
  obtain ⟨e,h⟩ := assigned (route s) ts r
  rw [binary_short _ (ok s (List.mem_range.mp hs)) (by omega)]

theorem ternary_deck (L r : Nat) (route : Nat → B → Option (Nat × Tap))
    (mask : Nat → Int) (ts : List B)
    (ok : ∀ s, s < L → ∀ c, c ∈ assign (route s) (initial Tap r) ts → ternary_ok c)
    (lt : ts.length < 3*(r+1)) :
    deck ternary L r route mask ts false = deck ternary L r route mask ts true := by
  apply sum_congr
  intro s hs
  obtain ⟨e,h⟩ := assigned (route s) ts r
  rw [ternary_short _ (ok s (List.mem_range.mp hs)) (by omega)]

end FiveSpots.Lower

/-!
The distinguishing selector sums. The special row is stated through
the exact assignment of private tests. Other rows are arbitrary,
subject only to the stated selector restriction.
-/

namespace FiveSpots.Lower
variable {A B : Type}

/-- A positive translate of a proper initial interval sends at least
one of the marked offsets outside the interval. -/
theorem out_of_range {L d s : Nat} (dp : 0 < d) (dl : d < L)
    (sp : 0 < s) (sl : s < L) : ∃ j, j < d ∧ d ≤ (s+j)%L := by
  by_cases h : s < d
  · exact ⟨d-s,by omega,by rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt dl] <;> omega⟩
  · exact ⟨0,dp,by rw [Nat.add_zero,Nat.mod_eq_of_lt sl];omega⟩

/-- A nontrivial translate also misses a target. -/
theorem missed_target {L d s : Nat} (dp : 0 < d) (dl : d < L)
    (sp : 0 < s) (sl : s < L) : ∃ i, i < d ∧ ∀ j, j < d → (s+j)%L ≠ i := by
  refine ⟨d+s-L,by omega,?_⟩
  intro j hj
  by_cases lo : s+j < L
  · rw [Nat.mod_eq_of_lt lo];omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega

def blank : Nat → List (Channel A) → Prop
  | _, [] => False
  | 0, c::_ => c.tests = []
  | i+1, _::cs => blank i cs

theorem blank_put (a : A) (cs : List (Channel A)) (i n : Nat)
    (h : blank i cs) (miss : n ≠ i) : blank i (put a n cs) := by
  induction cs generalizing i n with
  | nil => cases i <;> exact False.elim h
  | cons c cs ih =>
    cases i with
    | zero =>
      cases n with
      | zero => exact False.elim (miss rfl)
      | succ n => exact h
    | succ i =>
      cases n with
      | zero => exact h
      | succ n => exact ih i n h (by omega)

theorem blank_initial (r i : Nat) (hi : i < r+1) : blank i (initial A r) := by
  induction r generalizing i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ r ih =>
    have eq : initial A (r+1) = (⟨3,[]⟩ : Channel A) :: initial A r := by
      rw [initial,special,List.replicate_succ];rfl
    rw [eq]
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem blank_assign (ts : List B) (route : B → Option (Nat × A))
    (r i : Nat) (hi : i < r+1)
    (miss : ∀ t, t ∈ ts → ∀ n a, route t = some (n,a) → n ≠ i) :
    blank i (assign route (initial A r) ts) := by
  induction ts with
  | nil => exact blank_initial r i hi
  | cons t ts ih =>
    have h := ih (fun v hv => miss v (List.mem_cons_of_mem t hv))
    rw [assign]
    cases e : route t with
    | none => exact h
    | some d =>
      obtain ⟨n,a⟩ := d
      exact blank_put a _ i n h (miss t (by simp) n a e)

theorem blank_equal (eval : Reader A) (cs : List (Channel A)) (i : Nat)
    (h : blank i cs) : count eval cs false = count eval cs true := by
  have exists_empty : ∃ c, c ∈ cs ∧ c.tests = [] := by
    induction cs generalizing i with
    | nil => cases i <;> exact False.elim h
    | cons c cs ih =>
      cases i with
      | zero => exact ⟨c,by simp,h⟩
      | succ i =>
        obtain ⟨d,hd,empty⟩ := ih i h
        exact ⟨d,List.mem_cons_of_mem _ hd,empty⟩
  obtain ⟨c,hc,empty⟩ := exists_empty
  apply invisible eval cs c hc
  have eq : atPoint eval c false = atPoint eval c true := by
    funext u
    rw [atPoint,atPoint,empty]
    rfl
  rw [weight,weight,eq]

theorem only_zero (f : Nat → Int) (L : Nat) (pos : 0 < L)
    (h : ∀ s, 0 < s → s < L → f s = 0) : summed f (List.range L) = f 0 := by
  induction L with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [List.range_succ,sum_append]
      simp [summed]
    · rw [List.range_succ,sum_append,ih (by omega) (fun s hs lt => h s hs (by omega)),
          summed,h n (by omega) (by omega),summed,Int.zero_add,Int.add_zero]

def binMask (L d s : Nat) : Int :=
  if (List.range d).all (fun j => decide ((s+j)%L < d)) then 1 else 0

theorem mask_zero {L d : Nat} (dl : d < L) : binMask L d 0 = 1 := by
  have active : (List.range d).all (fun j => decide ((0+j)%L < d)) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have lt := List.mem_range.mp hj
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true lt
  rw [binMask,active];rfl

theorem mask_other {L d s : Nat} (dp : 0 < d) (dl : d < L)
    (sp : 0 < s) (sl : s < L) : binMask L d s = 0 := by
  obtain ⟨j,hj,h⟩ := out_of_range dp dl sp sl
  unfold binMask
  split
  · rename_i active
    have sub := List.all_eq_true.mp active j (List.mem_range.mpr hj)
    exact False.elim ((Nat.not_lt.mpr h) (of_decide_eq_true sub))
  · rfl

theorem binary_separates (L r : Nat) (dl : 2*(r+1) < L)
    (route : Nat → B → Option (Nat × Target)) (ts : List B)
    (base : assign (route 0) (initial Target r) ts = special pair r) :
    deck binary L r route (binMask L (2*(r+1))) ts false = 1 ∧
    deck binary L r route (binMask L (2*(r+1))) ts true = 0 := by
  have collapse (p : Bool) : deck binary L r route (binMask L (2*(r+1))) ts p =
      count binary (special pair r) p := by
    unfold deck
    rw [only_zero _ L (by omega),base,mask_zero dl,Int.one_mul]
    intro s sp sl
    rw [mask_other (by omega) dl sp sl,Int.zero_mul]
  rw [collapse,collapse]
  exact (binary_witness r).2

theorem ternary_separates (L r : Nat) (dl : r+1 < L)
    (route : Nat → B → Option (Nat × Tap)) (ts : List B)
    (base : assign (route 0) (initial Tap r) ts = special triple r)
    (sel : B → Nat) (span : ∀ t, t ∈ ts → sel t < r+1)
    (routed : ∀ s, s < L → ∀ t, t ∈ ts → ∀ n a, route s t = some (n,a) →
      n = (s + sel t)%L) :
    deck ternary L r route (fun _ => 1) ts false -
      deck ternary L r route (fun _ => 1) ts true = (-2 : Int)^(r+1) := by
  unfold deck
  rw [← sum_sub,only_zero _ L (by omega),base,Int.one_mul,Int.one_mul]
  · exact (ternary_witness r).2
  · intro s sp sl
    obtain ⟨i,hi,h⟩ := missed_target (by omega) dl sp sl
    have miss (t) (ht : t ∈ ts) (n) (a) (e : route s t = some (n,a)) : n ≠ i := by
      rw [routed s sl t ht n a e]
      exact h (sel t) (span t ht)
    rw [blank_equal ternary _ i (blank_assign ts (route s) r i hi miss),Int.sub_self]

end FiveSpots.Lower

/-!
Explicit test lists for the distinguishing rows of the routed model.
Each test carries its home index. At selector zero it returns to this
index. Other selector origins may change its residue test.
-/

namespace FiveSpots.Lower
variable {A B : Type}

def clear (cs : List (Channel A)) := cs.map (fun c => (⟨c.q,[]⟩ : Channel A))
def advance (t : Nat × A) : Nat × A := (t.1+1,t.2)

def queries : List (Channel A) → List (Nat × A)
  | [] => []
  | c::cs => c.tests.map (fun a => (0,a)) ++ (queries cs).map advance

theorem query_length (cs : List (Channel A)) : (queries cs).length = cost cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [queries,List.length_append,List.length_map,List.length_map,ih,cost]

theorem query_index (cs : List (Channel A)) (t : Nat × A) (h : t ∈ queries cs) :
    t.1 < cs.length := by
  induction cs generalizing t with
  | nil => simp [queries] at h
  | cons c cs ih =>
    rw [queries,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_pos _
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (ih a ha)

theorem front_tests (q : Nat) (xs : List A) (cs : List (Channel A))
    (ts : List (Nat × A)) (ds : List (Channel A))
    (h : assign some cs ts = ⟨q,[]⟩ :: ds) :
    assign some cs (xs.map (fun a => (0,a)) ++ ts) = ⟨q,xs⟩ :: ds := by
  induction xs with
  | nil => exact h
  | cons x xs ih => rw [List.map_cons,List.cons_append,assign,ih];rfl

theorem bypass (c : Channel A) (cs : List (Channel A)) (ts : List (Nat × A)) :
    assign some (c::cs) (ts.map advance) = c :: assign some cs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨n,a⟩ := t
    rw [List.map_cons,advance,assign,ih]
    rfl

theorem home (cs : List (Channel A)) : assign some (clear cs) (queries cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [queries]
    apply front_tests
    change assign some (_ :: clear cs) _ = _
    rw [bypass,ih]

theorem assign_eq (f g : B → Option (Nat × A)) (base : List (Channel A)) (ts : List B)
    (eq : ∀ t, t ∈ ts → f t = g t) : assign f base ts = assign g base ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u h => eq u (List.mem_cons_of_mem _ h))
    rw [assign,assign,eq t (by simp),tail]

theorem base_queries (f : Nat → Channel A) (h3 : (f 3).q = 3) (h5 : (f 5).q = 5)
    (r : Nat) (route : Nat × A → Option (Nat × A))
    (eq : ∀ t, t ∈ queries (special f r) → route t = some t) :
    assign route (initial A r) (queries (special f r)) = special f r := by
  have clears (n : Nat) : clear (special f n) = initial A n := by
    induction n with
    | zero =>
      change [(⟨(f 5).q,[]⟩ : Channel A)] = [⟨5,[]⟩]
      rw [h5]
    | succ n ih =>
      change (⟨(f 3).q,[]⟩ : Channel A) :: clear (special f n) = _
      rw [h3,ih]
      rfl
  rw [assign_eq route some _ _ eq,← clears,home]

def testBin (r : Nat) := queries (special pair r)
def testTri (r : Nat) := queries (special triple r)

theorem binary_queries (L r : Nat) (dl : 2*(r+1) < L)
    (route : Nat → Nat × Target → Option (Nat × Target))
    (home_row : ∀ t, t ∈ testBin r → route 0 t = some t) :
    (testBin r).length = 2*(r+1) ∧
    deck binary L r route (binMask L (2*(r+1))) (testBin r) false = 1 ∧
    deck binary L r route (binMask L (2*(r+1))) (testBin r) true = 0 := by
  exact ⟨(query_length _).trans (binary_witness r).1,
    binary_separates _ _ dl _ _ (base_queries pair rfl rfl r (route 0) home_row)⟩

theorem ternary_queries (L r : Nat) (dl : r+1 < L)
    (route : Nat → Nat × Tap → Option (Nat × Tap))
    (home_row : ∀ t, t ∈ testTri r → route 0 t = some t)
    (routed : ∀ s, s < L → ∀ t, t ∈ testTri r → ∀ n a, route s t = some (n,a) →
      n = (s + t.1)%L) :
    (testTri r).length = 3*(r+1) ∧
    deck ternary L r route (fun _ => 1) (testTri r) false -
      deck ternary L r route (fun _ => 1) (testTri r) true = (-2 : Int)^(r+1) := by
  have span (t) (ht : t ∈ testTri r) : t.1 < r+1 := by
    have q := query_index (special triple r) _ ht
    simpa [special] using q
  exact ⟨(query_length _).trans (ternary_witness r).1,
    ternary_separates _ _ dl _ _ (base_queries triple rfl rfl r (route 0) home_row)
      Prod.fst span routed⟩
end FiveSpots.Lower

/-! The common selector, bit and residue group in both lower-bound examples. -/
namespace FiveSpots.Lower.Board

abbrev Cell := Bool × Fin 3
abbrev Body (r : Nat) := (Fin r → Cell) × Fin 5
abbrev Site (L r : Nat) := Fin L × Body r

instance bitGroup : Ab Bool where
  zero := false
  add := Bool.xor
  neg := id
  assoc := Bool.xor_assoc
  comm := Bool.xor_comm
  zero_add := Bool.false_xor
  neg_add := Bool.xor_self

instance modGroup {n : Nat} [NeZero n] : Ab (Fin n) where
  toZero := inferInstance
  toAdd := inferInstance
  toNeg := inferInstance
  assoc a b c := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_add,Fin.val_add,Fin.val_add,
      Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  comm a b := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_add,Nat.add_comm]
  zero_add := Fin.zero_add
  neg_add a := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_neg,Fin.val_zero]
    split
    · next eq => rw [eq,Fin.val_zero,Nat.add_zero,Nat.zero_mod]
    · rw [Nat.sub_add_cancel (Nat.le_of_lt a.isLt),Nat.mod_self]

instance pairGroup {G H : Type} [Ab G] [Ab H] : Ab (G × H) where
  zero := (0,0)
  add a b := (a.1 + b.1,a.2 + b.2)
  neg a := (-a.1,-a.2)
  assoc a b c := Prod.ext (Ab.assoc a.1 b.1 c.1) (Ab.assoc a.2 b.2 c.2)
  comm a b := Prod.ext (Ab.comm a.1 b.1) (Ab.comm a.2 b.2)
  zero_add a := Prod.ext (Ab.zero_add a.1) (Ab.zero_add a.2)
  neg_add a := Prod.ext (Ab.neg_add a.1) (Ab.neg_add a.2)

instance functionGroup {I G : Type} [Ab G] : Ab (I → G) where
  zero := fun _ => 0
  add a b := fun i => a i + b i
  neg a := fun i => -a i
  assoc a b c := funext (fun i => Ab.assoc (a i) (b i) (c i))
  comm a b := funext (fun i => Ab.comm (a i) (b i))
  zero_add a := funext (fun i => Ab.zero_add (a i))
  neg_add a := funext (fun i => Ab.neg_add (a i))

end FiveSpots.Lower.Board

/-! Exact enumeration of the channel states on the common finite group. -/
namespace FiveSpots.Lower.Board
open Fourier.Inversion

def tail {r : Nat} (u : Body (r+1)) : Body r := (fun i => u.1 i.succ,u.2)

def encode : {r : Nat} → Bool → Body r → Point
  | 0, p, u => [(p,u.2.val)]
  | r+1, p, u => ((u.1 0).1,(u.1 0).2.val) :: encode (r := r) (p ^^ (u.1 0).1) (tail u)

theorem encode_zero (p : Bool) (u : Body 0) : encode p u = [(p,u.2.val)] := by
  rw [encode]

theorem encode_succ {r : Nat} (p : Bool) (u : Body (r+1)) :
    encode p u = ((u.1 0).1,(u.1 0).2.val)::encode (p ^^ (u.1 0).1) (tail u) := by
  rw [encode]

variable {X Y : Type}

def finList (n : Nat) : Listing (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩

def bitList : Listing Bool :=
  ⟨[false,true],by decide,fun b => by cases b <;> simp⟩

def relabel (L : Listing X) (f : X → Y) (g : Y → X)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) : Listing Y where
  elems := L.elems.map f
  nd := List.Pairwise.map f (fun x y ne eq =>
    ne ((left x).symm.trans ((congrArg g eq).trans (left y)))) L.nd
  all y := List.mem_map.mpr ⟨_,L.all (g y),right y⟩

def grid (L : Listing X) (M : Listing Y) : Listing (X × Y) where
  elems := L.elems.flatMap fun x => M.elems.map fun y => (x,y)
  nd := by
    have aux (l : List X) (nd : l.Nodup) :
        (l.flatMap fun x => M.elems.map fun y => (x,y)).Nodup := by
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨List.Pairwise.map _ (fun a b ne eq =>
          ne (congrArg Prod.snd eq)) M.nd,ih rest,?_⟩
        intro a ha b hb eq
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hb
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        have ident : x = z := congrArg Prod.fst eq
        exact out (ident.symm ▸ hz)
    exact aux L.elems L.nd
  all p := List.mem_flatMap.mpr ⟨p.1,L.all _,List.mem_map.mpr ⟨p.2,M.all _,rfl⟩⟩

def cells : Listing Cell := grid bitList (finList 3)

def prepend {r : Nat} (t : Cell × Body r) : Body (r+1) :=
  (Fin.cases (motive := fun _ => Cell) t.1 t.2.1,t.2.2)

theorem first_prepend {r : Nat} (t : Cell × Body r) : (prepend t).1 0 = t.1 := by
  simp only [prepend,Fin.cases_zero]

theorem tail_prepend {r : Nat} (t : Cell × Body r) : tail (prepend t) = t.2 := by
  apply Prod.ext
  · funext i
    simp only [prepend,tail,Fin.cases_succ]
  · rfl

theorem prepend_tail {r : Nat} (u : Body (r+1)) : prepend (u.1 0,tail u) = u := by
  apply Prod.ext
  · funext i
    induction i using Fin.cases with
    | zero => simp only [prepend,Fin.cases_zero]
    | succ i => simp only [prepend,tail,Fin.cases_succ]
  · rfl

def bodies : (r : Nat) → Listing (Body r)
  | 0 => relabel (finList 5) (fun j => (Fin.elim0,j)) Prod.snd (fun _ => rfl)
      (fun _ => Prod.ext (funext fun i => Fin.elim0 i) rfl)
  | r+1 => relabel (grid cells (bodies r)) prepend (fun u => (u.1 0,tail u))
      (fun t => Prod.ext (first_prepend t) (tail_prepend t)) prepend_tail

def sites (L r : Nat) [NeZero L] : Listing (Site L r) := grid (finList L) (bodies r)

theorem vals_fin (n : Nat) : (finList n).elems.map Fin.val = List.range n := by
  change (List.finRange n).map Fin.val = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.range_succ_eq_map,← ih,List.map_map]
    rfl

theorem encoded_positions (A : Type) (r : Nat) (p : Bool) :
    (bodies r).elems.map (encode p) = positions (initial A r) p := by
  induction r generalizing p with
  | zero => cases p <;> rfl
  | succ r ih =>
    change (List.map prepend ((cells.elems).flatMap fun c =>
      (bodies r).elems.map fun u => (c,u))).map (encode p) = _
    rw [List.map_map,List.map_flatMap]
    have one (c : Cell) :
        ((bodies r).elems.map fun u => (c,u)).map (encode p ∘ prepend) =
          (positions (initial A r) (p ^^ c.1)).map (fun y => (c.1,c.2.val)::y) := by
      rw [← ih,List.map_map,List.map_map,List.map_inj_left]
      intro u _
      simp only [Function.comp_apply,encode_succ,first_prepend,tail_prepend]
    simp only [one]
    have init : initial A (r+1) = ⟨3,[]⟩ :: initial A r := by
      rw [initial,initial,special,special,List.replicate_succ,List.cons_append]
    have blocks : cells.elems =
        ((finList 3).elems.map (fun i => (false,i))) ++
        ((finList 3).elems.map (fun i => (true,i))) := by rfl
    rw [init,positions,blocks,List.flatMap_append,List.flatMap_map,List.flatMap_map]
    cases p <;> rfl

theorem sum_mapped (f : Y → Int) (g : X → Y) (xs : List X) :
    summed f (xs.map g) = summed (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,summed,summed,ih]

theorem sum_grid (L : Listing X) (M : Listing Y) (f : X × Y → Int) :
    summed f (grid L M).elems = summed (fun x => summed (fun y => f (x,y)) M.elems) L.elems := by
  change summed f (L.elems.flatMap fun x => M.elems.map fun y => (x,y)) = _
  induction L.elems with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sum_append,sum_mapped,ih,summed]

theorem sum_sites (A : Type) (L r : Nat) [NeZero L] (p : Bool) (f : Nat → Point → Int) :
    summed (fun x : Site L r => f x.1.val (encode p x.2)) (sites L r).elems =
      summed (fun s => summed (f s) (positions (initial A r) p)) (List.range L) := by
  rw [sites,sum_grid,← vals_fin,← encoded_positions]
  simp only [sum_mapped]

end FiveSpots.Lower.Board

/-!
A generating list for the common group. Every generator increments the
selector and last residue while moving one bit-residue cell. Coprime
periods  L, 6 and 5  separate these three updates. The r generators
therefore span the whole board, including when r is one.
-/
namespace FiveSpots.Lower.Board
open Fourier.Gluing.Decomp

theorem isolate {G : Type} [Ab G] {gs : List G} {x y : G} {m n : Nat}
    (h : Combo gs (x+y)) (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (hx : mulN x m = 0) (hy : mulN y n = 0) : Combo gs x ∧ Combo gs y := by
  have take {a b : G} {k t : Nat} (g : Combo gs (a+b)) (hk : 0 < k)
      (ht : 0 < t) (cop : Nat.Coprime k t)
      (ha : mulN a k = 0) (hb : mulN b t = 0) : Combo gs a := by
    obtain ⟨u,v,eq⟩ := inverse ht hk cop.symm
    have key := times_mem g (t*u)
    rw [mulN_sum,mulN_mul b,hb,mulN_zero,add_zero,eq,mulN_add,mulN_mul a k,
      ha,mulN_zero,add_zero,mulN,mulN,Ab.zero_add] at key
    exact key
  exact ⟨take h hm hn co hx hy,take (by rw [Ab.comm];exact h) hn hm co.symm hy hx⟩

theorem residue_scale {n : Nat} [NeZero n] (k : Nat) :
    mulN (Fin.ofNat n 1) k = Fin.ofNat n k := by
  induction k with
  | zero => exact (Fin.ofNat_zero n).symm
  | succ k ih =>
    rw [mulN,ih]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_add_mod,Nat.add_mod_mod]

theorem pair_scale {G H : Type} [Ab G] [Ab H] (x : G) (y : H) (k : Nat) :
    mulN (x,y) k = (mulN x k,mulN y k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulN,ih];rfl

variable {r L : Nat} [NeZero L]

def pulse (i : Fin r) (z : Cell) : Fin r → Cell := fun j => if j=i then z else 0

theorem pulse_zero (i : Fin r) : pulse i 0 = 0 := by
  funext j
  change (if j=i then (0 : Cell) else 0) = 0
  split <;> rfl

theorem pulse_add (i : Fin r) (a b : Cell) :
    pulse i (a+b) = pulse i a + pulse i b := by
  funext j
  change pulse i (a+b) j = pulse i a j + pulse i b j
  unfold pulse
  split
  · rfl
  · exact (Ab.zero_add _).symm

def selectStep (L r : Nat) [NeZero L] : Site L r := (Fin.ofNat L 1,0)
def finalStep (L r : Nat) [NeZero L] : Site L r := (0,(0,Fin.ofNat 5 1))
def cellStep (L : Nat) [NeZero L] (i : Fin r) : Site L r := (0,(pulse i (true,1),0))
def generator (L : Nat) [NeZero L] (i : Fin r) : Site L r :=
  selectStep L r + (cellStep L i + finalStep L r)

theorem select_scale (L r : Nat) [NeZero L] (k : Nat) :
    mulN (selectStep L r) k = (Fin.ofNat L k,0) := by
  rw [selectStep,pair_scale,residue_scale,mulN_zero]

theorem final_scale (L r : Nat) [NeZero L] (k : Nat) :
    mulN (finalStep L r) k = (0,(0,Fin.ofNat 5 k)) := by
  rw [finalStep,pair_scale,pair_scale,residue_scale,mulN_zero,mulN_zero]

theorem cell_scale (L : Nat) [NeZero L] (i : Fin r) (k : Nat) :
    mulN (cellStep L i) k = (0,(pulse i (mulN ((true,1) : Cell) k),0)) := by
  rw [cellStep,pair_scale,pair_scale,mulN_zero,mulN_zero,
      ← map_times (pulse i) (pulse_zero i) (pulse_add i)]

theorem separate {gs : List (Site L r)} (i : Fin r) (h : Combo gs (generator L i))
    (co : Nat.Coprime L 30) :
    Combo gs (selectStep L r) ∧ Combo gs (cellStep L i) ∧ Combo gs (finalStep L r) := by
  have hs : mulN (selectStep L r) L = 0 := by rw [select_scale,Fin.ofNat_self];rfl
  have hf : mulN (finalStep L r) 5 = 0 := by rw [final_scale,Fin.ofNat_self];rfl
  have hc : mulN (cellStep L i) 6 = 0 := by
    rw [cell_scale,show mulN ((true,1) : Cell) 6 = 0 from by decide,pulse_zero];rfl
  have both : mulN (cellStep L i + finalStep L r) 30 = 0 := by
    rw [mulN_sum,show 30 = 6*5 by rfl,mulN_mul,hc,mulN_zero,Nat.mul_comm 6 5,
      mulN_mul,hf,mulN_zero,add_zero]
  unfold generator at h
  obtain ⟨sel,rest⟩ := isolate h (Nat.pos_of_ne_zero (NeZero.ne _)) (by decide) co hs both
  exact ⟨sel,isolate rest (by decide) (by decide) (by decide) hc hf⟩

theorem cell_span {gs : List (Site L r)} (h : ∀ i : Fin r, Combo gs (cellStep L i))
    (v : Fin r → Cell) : Combo gs (0,(v,0)) := by
  have each (i : Fin r) (z : Cell) : Combo gs (0,(pulse i z,0)) := by
    have reach : ∀ b : Bool, ∀ u : Fin 3, ∃ k : Fin 6,
        mulN ((true,1) : Cell) k.val = (b,u) := by decide
    obtain ⟨k,eq⟩ := reach z.1 z.2
    have key := times_mem (h i) k.val
    rw [cell_scale,eq] at key
    exact key
  have aux (l : List (Fin r)) (a : Fin r → Cell)
      (out : ∀ j, j ∉ l → a j = 0) : Combo gs (0,(a,0)) := by
    induction l generalizing a with
    | nil =>
      have eq : a = 0 := funext (fun j => out j (by simp only [List.not_mem_nil,not_false_eq_true]))
      rw [eq];exact Combo.zero _
    | cons i l ih =>
      let b : Fin r → Cell := fun j => if j=i then 0 else a j
      have out' (j : Fin r) (hj : j ∉ l) : b j = 0 := by
        unfold b
        split
        · rfl
        · next ne => exact out j (by simp only [List.mem_cons,ne,hj,or_self,not_false_eq_true])
      have eq : pulse i (a i) + b = a := by
        funext j
        change pulse i (a i) j + b j = a j
        unfold pulse b
        split
        · next e => rw [add_zero,e]
        · exact Ab.zero_add _
      have key := (each i (a i)).add (ih b out')
      change Combo gs ((0 : Fin L) + 0,(pulse i (a i) + b,(0 : Fin 5) + 0)) at key
      rwa [Ab.zero_add,Ab.zero_add,eq] at key
  exact aux (List.finRange r) v (fun j hj => False.elim (hj (List.mem_finRange j)))

theorem board_rank (r L : Nat) [NeZero L] (hr : 1 ≤ r) (co : Nat.Coprime L 30) :
    Fourier.Gluing.Decomp.RankBound (Site L r) r := by
  let gs := List.ofFn (generator (r := r) L)
  have all (i : Fin r) := separate i
    (mem_combo (gs := gs) (List.mem_ofFn.mpr ⟨i,rfl⟩)) co
  refine ⟨gs,Nat.le_of_eq List.length_ofFn,?_⟩
  rintro ⟨s,v,u⟩
  obtain ⟨sel,_,last⟩ := all ⟨0,hr⟩
  have x := times_mem sel s.val
  have y := times_mem last u.val
  rw [select_scale,Fin.ofNat_val_eq_self] at x
  rw [final_scale,Fin.ofNat_val_eq_self] at y
  have z := cell_span (fun i => (all i).2.1) v
  have h := x.add (z.add y)
  change Combo gs (s + (0 + 0), (0 + (v + 0),0 + (0 + u))) at h
  rw [Ab.zero_add,add_zero,Ab.zero_add,add_zero,Ab.zero_add,Ab.zero_add] at h
  exact ⟨_,0,h,Combo.zero _,by rw [show -(0 : Site L r) = 0 from (neg_unique (Ab.zero_add _)).symm,add_zero]⟩

end FiveSpots.Lower.Board

/-! Reading the product at one actual board position by assigning tests
to channels. The routing is valid for repeated offsets. -/
namespace FiveSpots.Lower.Board
variable {A B : Type}

def slot (v : Point) (i : Nat) : Bool × Nat :=
  (v[i]?).getD (false,0)

def effect (e : Reader A) (v : Point) : Option (Nat × A) → Int
  | none => 1
  | some (i,a) => e a (slot v i).1 (slot v i).2

theorem signal_put (e : Reader A) (a : A) (cs : List (Channel A)) (v : Point)
    (len : v.length = cs.length) (i : Nat) (lt : i < cs.length) :
    signal e (put a i cs) v = effect e v (some (i,a)) * signal e cs v := by
  induction cs generalizing v i with
  | nil => simp at lt
  | cons c cs ih =>
    cases v with
    | nil => simp at len
    | cons x v =>
      obtain ⟨b,u⟩ := x
      simp only [List.length_cons] at len lt
      cases i with
      | zero =>
        change (e a b u * atPoint e c b u) * signal e cs v =
          e a b u * (atPoint e c b u * signal e cs v)
        rw [Int.mul_assoc]
      | succ i =>
        rw [put,signal,ih v (by omega) i (by omega),signal]
        change _ = effect e v (some (i,a)) * _
        rw [← Int.mul_assoc,Int.mul_comm (atPoint e c b u),Int.mul_assoc]

theorem equal_shape (a : A) (cs : List (Channel A)) (i : Nat) (p : Bool) :
    positions (put a i cs) p = positions cs p := by
  induction cs generalizing i p with
  | nil => rw [put]
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [put,positions,positions,ih,ih]

theorem same_positions (route : B → Option (Nat × A)) (cs : List (Channel A))
    (ts : List B) (p : Bool) : positions (assign route cs ts) p = positions cs p := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [assign]
    cases route t with
    | none => exact ih
    | some d =>
      obtain ⟨i,a⟩ := d
      exact (equal_shape _ _ _ _).trans ih

theorem position_length (cs : List (Channel A)) (p : Bool) (v : Point)
    (hv : v ∈ positions cs p) : v.length = cs.length := by
  induction cs generalizing p v with
  | nil =>
    cases p <;> simp [positions] at hv
    subst v
    rfl
  | cons c cs ih =>
    rw [positions] at hv
    rcases List.mem_append.mp hv with h|h <;>
      obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp h <;>
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh <;>
      rw [List.length_cons,List.length_cons,ih _ z hz]

theorem initial_one (e : Reader A) (r : Nat) (v : Point) (len : v.length = r+1) :
    signal e (initial A r) v = 1 := by
  induction r generalizing v with
  | zero =>
    match v with
    | [] => simp at len
    | [x] => rfl
    | _::_::_ => simp at len
  | succ r ih =>
    have eq : initial A (r+1) = (⟨3,[]⟩ : Channel A) :: initial A r := by
      rw [initial,special,List.replicate_succ];rfl
    cases v with
    | nil => simp at len
    | cons x v =>
      rw [eq,signal,ih _ (by simpa only [List.length_cons,Nat.succ.injEq] using len)]
      rfl

theorem eval_assignment (e : Reader A) (route : B → Option (Nat × A)) (r : Nat)
    (valid : ∀ t i a, route t = some (i,a) → i < r+1)
    (v : Point) (len : v.length = r+1) (ts : List B) :
    signal e (assign route (initial A r) ts) v =
      prod (fun t => effect e v (route t)) ts := by
  induction ts with
  | nil => exact initial_one e r v len
  | cons t ts ih =>
    rw [assign,prod]
    cases eq : route t with
    | none => rw [effect,Int.one_mul];exact ih
    | some d =>
      obtain ⟨i,a⟩ := d
      have h := (assigned route ts r).1
      rw [signal_put e a _ _ (len.trans h.symm) i (h.symm ▸ valid t i a eq),ih]

def channels (e : Reader A) (route : B → Option (Nat × A)) (v : Point) (ts : List B) :=
  prod (fun t => effect e v (route t)) ts

theorem row_equation (e : Reader A) (route : B → Option (Nat × A)) (r : Nat)
    (valid : ∀ t i a, route t = some (i,a) → i < r+1)
    (p : Bool) (ts : List B) (mask : Int) :
    summed (fun v => mask * channels e route v ts) (positions (initial A r) p) =
      mask * count e (assign route (initial A r) ts) p := by
  rw [count,same_positions,sum_mul]
  apply congrArg (mask * ·)
  apply sum_congr
  intro v hv
  have len := position_length _ _ _ hv
  rw [initial,special,List.length_append,List.length_replicate] at len
  exact (eval_assignment e route r valid v len ts).symm

def Valid (P : Nat → A → Prop) (c : Channel A) := ∀ a, a ∈ c.tests → P c.q a

theorem valid_put {P : Nat → A → Prop} (a : A) (cs : List (Channel A)) (i : Nat)
    (base : ∀ c, c ∈ cs → Valid P c)
    (ok : ∀ c, cs[i]? = some c → P c.q a) :
    ∀ c, c ∈ put a i cs → Valid P c := by
  induction cs generalizing i with
  | nil => simp [put]
  | cons c cs ih =>
    intro d hd
    cases i with
    | zero =>
      rw [put] at hd
      rcases List.mem_cons.mp hd with rfl | tail
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact ok c rfl
        · exact base c (by simp) x tail
      · exact base d (List.mem_cons_of_mem c tail)
    | succ i =>
      rw [put] at hd
      rcases List.mem_cons.mp hd with rfl | tail
      · exact base _ (by simp)
      · exact ih i (fun d h => base d (List.mem_cons_of_mem _ h)) (fun d h => ok d h) d tail

def qsize (r i : Nat) := if i < r then 3 else 5

theorem q_put (a : A) (cs : List (Channel A)) (j i : Nat) :
    ((put a j cs)[i]?).map Channel.q = (cs[i]?).map Channel.q := by
  induction cs generalizing j i with
  | nil => rw [put]
  | cons c cs ih =>
    cases j <;> cases i <;> first | rfl | exact ih _ _

theorem q_assign (route : B → Option (Nat × A)) (ts : List B) (r i : Nat)
    (c : Channel A) (hc : (assign route (initial A r) ts)[i]? = some c) :
    c.q = qsize r i := by
  have he : ((assign route (initial A r) ts)[i]?).map Channel.q =
      ((initial A r)[i]?).map Channel.q := by
    clear hc
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [assign]
      cases route t with
      | none => exact ih
      | some d =>
        obtain ⟨j,a⟩ := d
        exact (q_put _ _ _ _).trans ih
  rw [hc] at he
  clear hc
  change some c.q = _ at he
  induction r generalizing i with
  | zero =>
    cases i with
    | zero => exact Option.some.inj he
    | succ i => simp [initial,special] at he
  | succ r ih =>
    have hh : initial A (r+1) = (⟨3,[]⟩ : Channel A) :: initial A r := by
      rw [initial,special,List.replicate_succ];rfl
    rw [hh] at he
    cases i with
    | zero => exact Option.some.inj he
    | succ i =>
      simpa only [qsize,Nat.succ_lt_succ_iff] using ih i he

theorem valid_assign (P : Nat → A → Prop) (route : B → Option (Nat × A))
    (r : Nat) (ok : ∀ t i a, route t = some (i,a) → P (qsize r i) a)
    (ts : List B) : ∀ c, c ∈ assign route (initial A r) ts → Valid P c := by
  induction ts with
  | nil =>
    intro c hc
    change c ∈ List.replicate r (⟨3,[]⟩ : Channel A) ++ [⟨5,[]⟩] at hc
    rcases List.mem_append.mp hc with h | h
    · have eq := (List.mem_replicate.mp h).2
      subst c
      simp [Valid]
    · simp at h
      subst c
      simp [Valid]
  | cons t ts ih =>
    rw [assign]
    cases he : route t with
    | none => exact ih
    | some d =>
      obtain ⟨i,a⟩ := d
      exact valid_put a _ _ ih (fun c hc => (q_assign _ _ _ _ _ hc).symm ▸ ok t i a he)

end FiveSpots.Lower.Board

/-!
Realize the distinguishing requests as lists of offsets in the common
selector, bit and residue group. Only the stated routing rules are used.
-/
namespace FiveSpots.Lower.Board

def bmask (L r : Nat) (ts : List (Site L r)) (s : Nat) :=
  if ts.all (fun t => decide ((s+t.1.val)%L < 2*(r+1))) then (1:Int) else 0

def binary_label (j : Nat) : Nat × Target :=
  (j/2, fun b => if j%2 = 0 then 0 else if b then 1 else 0)

theorem binary_range (r : Nat) :
    (List.range (2*(r+1))).map binary_label = testBin r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ 2 (r+1),List.range_succ_eq_map,List.range_succ_eq_map]
    have shift : (binary_label ∘ Nat.succ) ∘ Nat.succ = advance ∘ binary_label := by
      funext j
      change binary_label (j+1+1) = advance (binary_label j)
      unfold advance binary_label
      simp only [show (j+1+1)/2 = j/2+1 by omega,show (j+1+1)%2 = j%2 by omega]
    rw [List.map_cons,List.map_map,List.map_cons,List.map_map,shift,← List.map_map,ih]
    rfl

theorem assign_map {A B I : Type} (route : B → Option (Nat × A)) (f : I → B)
    (g : I → Nat × A) (xs : List I) (base : List (Channel A))
    (h : ∀ i, i ∈ xs → route (f i) = some (g i)) :
    assign route base (xs.map f) = assign some base (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,assign,assign,h i (by simp),
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

theorem binary_witness_sites {L r : Nat} [NeZero L] (dl : 2*(r+1)<L)
    (route : Nat → Site L r → Option (Nat × Target))
    (home : ∀ t : Site L r, t.2 = 0 → t.1.val < 2*(r+1) →
      route 0 t = some (t.1.val/2, fun b => if t.1.val % 2 = 0 then 0 else if b then 1 else 0)) :
    ∃ ts : List (Site L r), ts.length = 2*(r+1) ∧
      deck binary L r route (bmask L r ts) ts false = 1 ∧
      deck binary L r route (bmask L r ts) ts true = 0 := by
  let f (i : Nat) : Site L r := (Fin.ofNat L i, 0)
  let js := List.range (2*(r+1))
  let ts := js.map f
  have sel (i : Nat) (hi : i ∈ js) : (f i).1.val = i := by
    have lt : i < 2*(r+1) := List.mem_range.mp hi
    exact (Fin.val_ofNat L i).trans (Nat.mod_eq_of_lt (by omega))
  have at_zero (i : Nat) (hi : i ∈ js) : route 0 (f i) = some (binary_label i) := by
    have h := home (f i) rfl (by rw [sel i hi];exact List.mem_range.mp hi)
    rw [sel i hi] at h
    exact h
  have base : assign (route 0) (initial Target r) ts = special pair r := by
    rw [assign_map (route 0) f binary_label js _ at_zero]
    unfold js
    rw [binary_range]
    exact base_queries pair rfl rfl r some (fun _ _ => rfl)
  have same_mask : bmask L r ts = binMask L (2*(r+1)) := by
    funext s
    have eq : ts.map (fun t => t.1.val) = js := by
      unfold ts
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun i hi => sel i hi)).trans (List.map_id _)
    have same := congrArg (fun l => l.all (fun j => decide ((s+j)%L < 2*(r+1)))) eq
    rw [List.all_map] at same
    unfold bmask binMask
    rw [← same]
    rfl
  refine ⟨ts,by simp [ts,js],?_⟩
  rw [same_mask]
  exact binary_separates L r dl route ts base

/-- Every special test remembers the correct residue size at its home index. -/
theorem triple_member (r : Nat) (t : Nat × Tap) (ht : t ∈ testTri r) :
    t.2 ∈ (triple (if t.1 < r then 3 else 5)).tests := by
  induction r generalizing t with
  | zero =>
    change t ∈ ((triple 5).tests.map (fun a => (0,a))) ++ [] at ht
    rw [List.append_nil] at ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact ha
  | succ r ih =>
    change t ∈ ((triple 3).tests.map (fun a => (0,a))) ++ (testTri r).map advance at ht
    rcases List.mem_append.mp ht with front | rest
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp front
      exact ha
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp rest
      change a.2 ∈ (triple (if a.1+1 < r+1 then 3 else 5)).tests
      simpa only [Nat.succ_lt_succ_iff] using ih a ha

theorem realize_queries {A B : Type} (route : B → Option (Nat × A))
    (ok : B → Prop) (qs : List (Nat × A)) (base : List (Channel A))
    (exists_site : ∀ q, q ∈ qs → ∃ t, ok t ∧ route t = some q) :
    ∃ ts : List B, ts.length = qs.length ∧ (∀ t, t ∈ ts → ok t) ∧
      assign route base ts = assign some base qs := by
  induction qs with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons q qs ih =>
    obtain ⟨t,ht,eq⟩ := exists_site q (by simp)
    obtain ⟨ts,len,valid,tail⟩ := ih (fun u hu => exists_site u (List.mem_cons_of_mem _ hu))
    refine ⟨t::ts,by rw [List.length_cons,List.length_cons,len],?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact ht
      · exact valid _ h
    · rw [assign,assign,eq,tail]

theorem ternary_witness_sites {L r : Nat} [NeZero L] (dl : r+1 < L)
    (route : Nat → Site L r → Option (Nat × Tap))
    (home : ∀ i, i < r+1 → ∀ a, a ∈ (triple (if i<r then 3 else 5)).tests →
      ∃ t : Site L r, t.1.val = i ∧ route 0 t = some (i,a))
    (routed : ∀ s, s < L → ∀ t : Site L r, ∀ n a, route s t = some (n,a) →
      n = (s+t.1.val)%L) :
    ∃ ts : List (Site L r), ts.length = 3*(r+1) ∧
      deck ternary L r route (fun _ => 1) ts false -
        deck ternary L r route (fun _ => 1) ts true = (-2 : Int)^(r+1) := by
  have exists_site (q) (hq : q ∈ testTri r) :
      ∃ t : Site L r, t.1.val < r+1 ∧ route 0 t = some q := by
    have hi : q.1 < r+1 := by
      simpa [special] using query_index (special triple r) q hq
    obtain ⟨t,sel,eq⟩ := home q.1 hi q.2 (triple_member r q hq)
    exact ⟨t,by rw [sel];exact hi,eq⟩
  obtain ⟨ts,len,valid,base⟩ := realize_queries (route 0) (fun t => t.1.val < r+1)
    (testTri r) (initial Tap r) exists_site
  exact ⟨ts,len.trans ((query_length _).trans (ternary_witness r).1),
    ternary_separates L r dl route ts (base.trans (base_queries triple rfl rfl r some
      (fun _ _ => rfl))) (fun t => t.1.val) valid (fun s hs t _ => routed s hs t)⟩

end FiveSpots.Lower.Board

/-! The channel at an offset is computed by adding its bit and private
residue. The last bit is the prescribed parity plus all earlier bits. -/
namespace FiveSpots.Lower.Board

theorem slot_lt {r : Nat} (p : Bool) (u : Body r) (i : Nat) (lt : i < r+1) :
    (slot (encode p u) i).2 < qsize r i := by
  induction r generalizing i p with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact u.2.isLt
  | succ r ih =>
    cases i with
    | zero => exact (u.1 0).2.isLt
    | succ i =>
      have qs : qsize (r+1) (i+1) = qsize r i := by
        simp only [qsize,Nat.succ_lt_succ_iff]
      rw [qs]
      exact ih (p ^^ (u.1 0).1) (tail u) i (by omega)

theorem slot_add_parity {r : Nat} (p b : Bool) (u v : Body r) (i : Nat) (lt : i < r+1) :
    slot (encode (p ^^ b) (u+v)) i =
      ((slot (encode p u) i).1 ^^ (slot (encode b v) i).1,
       ((slot (encode p u) i).2 + (slot (encode b v) i).2) % qsize r i) := by
  induction r generalizing i p b with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have qs : qsize (r+1) (i+1) = qsize r i := by
        simp only [qsize,Nat.succ_lt_succ_iff]
      have rearrange : (p ^^ b ^^ ((u+v).1 0).1) =
          ((p ^^ (u.1 0).1) ^^ (b ^^ (v.1 0).1)) := by
        change (p ^^ b ^^ ((u.1 0).1 ^^ (v.1 0).1)) = _
        rw [Bool.xor_assoc,← Bool.xor_assoc b,Bool.xor_comm b,
          Bool.xor_assoc (u.1 0).1,Bool.xor_assoc]
      rw [qs,encode_succ,encode_succ p,encode_succ b,rearrange]
      exact ih (p ^^ (u.1 0).1) (b ^^ (v.1 0).1) (tail u) (tail v) i (by omega)

theorem slot_add {r : Nat} (p : Bool) (u v : Body r) (i : Nat) (lt : i < r+1) :
    slot (encode p (u+v)) i =
      ((slot (encode p u) i).1 ^^ (slot (encode false v) i).1,
       ((slot (encode p u) i).2 + (slot (encode false v) i).2) % qsize r i) := by
  simpa only [Bool.xor_false] using slot_add_parity p false u v i lt

theorem slot_zero {r : Nat} (i : Nat) (lt : i < r+1) :
    slot (encode false (0 : Body r)) i = (false,0) := by
  induction r generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem slot_one {r : Nat} (i : Nat) (lt : i < r+1) :
    ∃ v : Body r, slot (encode false v) i = (false,1) := by
  induction r generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact ⟨(Fin.elim0,1),rfl⟩
  | succ r ih =>
    cases i with
    | zero => exact ⟨(fun _ => (false,1),0),rfl⟩
    | succ i =>
      obtain ⟨v,h⟩ := ih i (by omega)
      refine ⟨prepend ((false,0),v),?_⟩
      rw [encode_succ,first_prepend,tail_prepend]
      exact h

end FiveSpots.Lower.Board

/-! Connect the integer channel sum with the two count conventions,
and verify invariance of each count under translations. -/
namespace FiveSpots.Lower.Board

variable {Z : Type} [Ab Z]

theorem bool_read (b : Z → Bool) (x : Z) (ts : List Z) :
    prod (fun t => if b (x+t) then 1 else 0) ts =
      if Fourier.Spectrum.hit b x ts then 1 else 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [prod,ih]
    cases h : b (x+t) <;> simp [Fourier.Spectrum.hit,h]

theorem bool_count (xs : List Z) (b : Z → Bool) (ts : List Z) :
    (Fourier.Spectrum.count xs b ts : Int) =
      summed (fun x => prod (fun t => if b (x+t) then 1 else 0) ts) xs := by
  unfold Fourier.Spectrum.count
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [summed,bool_read,← ih]
    cases h : Fourier.Spectrum.hit b x ts <;> simp [h,Int.add_comm]

theorem nat_read (b : Z → Nat) (x : Z) (ts : List Z) :
    prod (fun t => (b (x+t) : Int)) ts = (Fourier.Inversion.Three.reads b x ts : Int) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [prod,ih,Fourier.Inversion.Three.reads,Int.natCast_mul]

theorem nat_count (xs : List Z) (b : Z → Nat) (ts : List Z) :
    (Fourier.Inversion.Three.count xs b ts : Int) =
      summed (fun x => prod (fun t => (b (x+t) : Int)) ts) xs := by
  unfold Fourier.Inversion.Three.count
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [summed,nat_read,List.map_cons,List.sum_cons,Int.natCast_add,ih]

theorem summed_shift (L : Fourier.Inversion.Listing Z) (t : Z) (f : Z → Int) :
    summed (fun x => f (t+x)) L.elems = summed f L.elems := by
  letI : Ab Int := {
    toAdd := inferInstance
    toZero := inferInstance
    toNeg := inferInstance
    assoc := Int.add_assoc
    comm := Int.add_comm
    zero_add := Int.zero_add
    neg_add := fun z => by omega
  }
  have convert (g : Z → Int) (xs : List Z) : summed g xs = total g xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [summed,total,ih]
  rw [convert,convert,L.translate]

theorem bool_shift (L : Fourier.Inversion.Listing Z) {b c : Z → Bool}
    (t : Z) (eq : ∀ x, b x = c (t+x)) (ts : List Z) :
    Fourier.Spectrum.count L.elems b ts = Fourier.Spectrum.count L.elems c ts := by
  apply Int.ofNat_inj.mp
  rw [bool_count,bool_count]
  simp only [eq,← Ab.assoc]
  exact summed_shift L t (fun x => prod (fun u => if c (x+u) then 1 else 0) ts)

theorem nat_shift (L : Fourier.Inversion.Listing Z) {b c : Z → Nat}
    (t : Z) (eq : ∀ x, b x = c (t+x)) (ts : List Z) :
    Fourier.Inversion.Three.count L.elems b ts =
      Fourier.Inversion.Three.count L.elems c ts := by
  apply Int.ofNat_inj.mp
  rw [nat_count,nat_count]
  simp only [eq,← Ab.assoc]
  exact summed_shift L t (fun x => prod (fun u => (c (x+u) : Int)) ts)

end FiveSpots.Lower.Board

/-!
A binary witness forces the generator bound for the common group to be
sharp. If a smaller positive number of generators sufficed, its binary
upper bound would translate that witness. Rank zero is impossible
because the final residue can take two distinct values.
-/
namespace FiveSpots.Lower.Board
open Fourier Fourier.Gluing.Decomp Fourier.Inversion

def BinHard {Z : Type} [Ab Z] (L : Listing Z) (r : Nat) : Prop :=
  ∃ b c : Z → Bool, Spectrum.SameCounts L.elems (2*r+1) b c ∧
    ¬ ∃ t : Z, ∀ x : Z, b x = c (t+x)

def TriHard {Z : Type} [Ab Z] (L : Listing Z) (r : Nat) : Prop :=
  ∃ b c : Z → Fin 3,
    Three.SameData L.elems (3*r+2) (fun x => (b x).val) (fun x => (c x).val) ∧
    ¬ ∃ t : Z, ∀ x : Z, b x = c (t+x)

theorem choose_L (r : Nat) : ∃ L : Nat, 2*(r+1) < L ∧ Nat.Coprime L 30 := by
  refine ⟨30*(r+1)+1,by omega,?_⟩
  unfold Nat.Coprime
  rw [Nat.add_comm,Nat.gcd_add_mul_left_left,Nat.gcd_one_left]

theorem no_empty_generators (L r : Nat) [NeZero L] : ¬ RankBound (Site L r) 0 := by
  rintro ⟨gs,le,span⟩
  have eq : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  obtain ⟨u,v,hu,hv,h⟩ := span (0,(0,1))
  change u = 0 at hu
  change v = 0 at hv
  rw [hu,hv,add_neg] at h
  have bad : (1 : Fin 5) = 0 := congrArg (fun x : Site L r => x.2.2) h
  exact (by decide : (1 : Fin 5) ≠ 0) bad

theorem exact_rank {R : Type} [Coeff R] [OfNat R 1] [Law R]
    (K : Scalars R) (r L : Nat) [NeZero L] (hr : 1 ≤ r) (co : Nat.Coprime L 30)
    (hard : BinHard (sites L r) r) :
    RankBound (Site L r) r ∧ ∀ n : Nat, n < r → ¬ RankBound (Site L r) n := by
  refine ⟨board_rank r L hr co,?_⟩
  intro n lt bound
  by_cases z : n = 0
  · subst n
    exact no_empty_generators L r bound
  obtain ⟨b,c,same,ne⟩ := hard
  have lower : Spectrum.SameCounts (sites L r).elems (2*n+2) b c :=
    fun ts pos hi => same ts pos (by omega)
  exact ne (Cyclic.positive_from_scalars K (sites L r) (by omega) bound lower)

end FiveSpots.Lower.Board

/-!
Concrete values on the selector, bit and private residue coordinates.
Each offset contributes either an inactive factor or one translated test.
-/
namespace FiveSpots.Lower.Board
variable {L r : Nat}

def back (q x a : Nat) := (a+(q-x))%q

theorem q_options (r i : Nat) : qsize r i = 3 ∨ qsize r i = 5 := by
  unfold qsize
  split <;> simp

theorem back_ok (r i x a : Nat) : back (qsize r i) x a < qsize r i :=
  Nat.mod_lt _ (by have := q_options r i;omega)

theorem back_value {q u x a : Nat} (size : q = 3 ∨ q = 5)
    (hu : u < q) (hx : x < q) (ha : a ≤ 1) :
    delta (back q x a) u = delta a ((u+x)%q) := by
  unfold delta back
  rcases size with rfl | rfl <;> split <;> split <;> omega

def target (j : Nat) (b : Bool) : Nat :=
  if j%2 = 0 then 0 else if b then 1 else 0

theorem target_small (j : Nat) (b : Bool) : target j b ≤ 1 := by
  unfold target
  split <;> first | decide | split <;> decide

def binaryBoard (p : Bool) (x : Site L r) : Bool :=
  let j := x.1.val
  let a := slot (encode p x.2) (j/2)
  if j < 2*(r+1) then decide (a.2 = target j a.1) else false

def ternaryValue (p : Bool) (x : Site L r) : Int :=
  let i := x.1.val
  let a := slot (encode p x.2) i
  if i < r+1 then ternary ⟨0,1⟩ a.1 a.2 else 1

theorem ternary_range (p : Bool) (x : Site L r) :
    0 ≤ ternaryValue p x ∧ ternaryValue p x ≤ 2 := by
  simp only [ternaryValue,ternary,tap,delta]
  split <;> first | omega | split <;> split <;> split <;> omega

def ternaryBoard (p : Bool) (x : Site L r) : Fin 3 :=
  ⟨(ternaryValue p x).toNat,by have := ternary_range p x;omega⟩

theorem ternary_as_int (p : Bool) (x : Site L r) :
    ((ternaryBoard p x).val : Int) = ternaryValue p x :=
  Int.toNat_of_nonneg (ternary_range p x).1

def binTest (r j : Nat) (v : Point) : Target :=
  let a := slot v (j/2)
  fun b => back (qsize r (j/2)) a.2 (target j (b ^^ a.1))

def triTest (r i : Nat) (v : Point) : Tap :=
  let a := slot v i
  let lo := back (qsize r i) a.2 0
  let hi := back (qsize r i) a.2 1
  if a.1 then ⟨hi,lo⟩ else ⟨lo,hi⟩

def binRoute (s : Nat) (t : Site L r) : Option (Nat × Target) :=
  let j := (s+t.1.val)%L
  if j < 2*(r+1) then some (j/2,binTest r j (encode false t.2)) else none

def triRoute (s : Nat) (t : Site L r) : Option (Nat × Tap) :=
  let i := (s+t.1.val)%L
  if i < r+1 then some (i,triTest r i (encode false t.2)) else none

theorem bin_domain (s : Nat) (t : Site L r) (i : Nat) (a : Target)
    (h : binRoute s t = some (i,a)) : i < r+1 ∧ ∀ b, a b < qsize r i := by
  simp only [binRoute] at h
  split at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by omega,fun _ => back_ok _ _ _ _⟩
  · contradiction

theorem tri_domain (s : Nat) (t : Site L r) (i : Nat) (a : Tap)
    (h : triRoute s t = some (i,a)) :
    i < r+1 ∧ i = (s+t.1.val)%L ∧ a.pos < qsize r i ∧ a.neg < qsize r i := by
  simp only [triRoute] at h
  split at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨by assumption,rfl,?_⟩
    simp only [triTest]
    split <;> exact ⟨back_ok _ _ _ _,back_ok _ _ _ _⟩
  · contradiction

theorem bin_valid (s : Nat) (ts : List (Site L r)) :
    ∀ c, c ∈ assign (binRoute s) (initial Target r) ts → binary_ok c :=
  valid_assign (fun q (a : Target) => ∀ b, a b < q) _ r (fun t i a h => (bin_domain s t i a h).2) ts

theorem tri_valid (s : Nat) (ts : List (Site L r)) :
    ∀ c, c ∈ assign (triRoute s) (initial Tap r) ts → ternary_ok c :=
  valid_assign (fun q (a : Tap) => a.pos < q ∧ a.neg < q) _ r
    (fun t i a h => (tri_domain s t i a h).2.2) ts

theorem tap_shift {q u x : Nat} (size : q = 3 ∨ q = 5)
    (hu : u < q) (hx : x < q) (b d : Bool) :
    ternary ⟨0,1⟩ (b ^^ d) ((u+x)%q) =
      ternary (if d then ⟨back q x 1,back q x 0⟩ else ⟨back q x 0,back q x 1⟩) b u := by
  cases b <;> cases d <;>
    simp only [ternary,tap,Bool.xor_false,Bool.false_xor,Bool.xor_self,
      Bool.false_eq_true,ite_false,ite_true,back_value size hu hx (Nat.le_refl 1),
      back_value size hu hx (Nat.zero_le 1)] <;> omega

end FiveSpots.Lower.Board

/-! Transfer both product sums to the concrete cyclic selector group. -/
namespace FiveSpots.Lower.Board
variable {L r : Nat} [NeZero L]

theorem binary_factor (p : Bool) (x t : Site L r)
    (h : (x.1.val+t.1.val)%L < 2*(r+1)) :
    (if binaryBoard p (x+t) then (1:Int) else 0) =
      effect binary (encode p x.2) (binRoute x.1.val t) := by
  let j := (x.1.val+t.1.val)%L
  have lt : j/2 < r+1 := by unfold j;omega
  have idx : (x+t).1.val = j := Fin.val_add x.1 t.1
  have body : (x+t).2 = x.2 + t.2 := rfl
  have sel : j < 2*(r+1) := h
  have route : binRoute x.1.val t = some (j/2,binTest r j (encode false t.2)) :=
    ite_eq_left sel
  rw [route,effect]
  simp only [binaryBoard,idx,sel,ite_true,body,slot_add p x.2 t.2 _ lt,decide_eq_true_eq]
  unfold binary binTest
  simp only [back_value (q_options r (j/2)) (slot_lt p x.2 _ lt)
    (slot_lt false t.2 _ lt) (target_small _ _)]
  unfold delta
  simp only

theorem binary_product (p : Bool) (x : Site L r) (ts : List (Site L r)) :
    prod (fun t => if binaryBoard p (x+t) then 1 else 0) ts =
      bmask L r ts x.1.val * channels binary (binRoute x.1.val) (encode p x.2) ts := by
  unfold channels
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases onRow : (x.1.val+t.1.val)%L < 2*(r+1)
    · have mask : bmask L r (t::ts) x.1.val = bmask L r ts x.1.val := by
        simp only [bmask,List.all_cons,decide_eq_true onRow,Bool.true_and]
      rw [prod,prod,mask,binary_factor p x t onRow,ih,← Int.mul_assoc,
        Int.mul_comm _ (bmask L r ts x.1.val),Int.mul_assoc]
    · have miss : binaryBoard p (x+t) = false := by
        have h : (x+t).1.val = (x.1.val+t.1.val)%L := Fin.val_add _ _
        simp only [binaryBoard,h,ite_eq_right onRow]
      have mask : bmask L r (t::ts) x.1.val = 0 := by
        simp [bmask,onRow]
      rw [prod,miss,mask];simp

theorem ternary_factor (p : Bool) (x t : Site L r) :
    ((ternaryBoard p (x+t)).val : Int) = effect ternary (encode p x.2) (triRoute x.1.val t) := by
  let i := (x.1.val+t.1.val)%L
  have idx : (x+t).1.val = i := Fin.val_add x.1 t.1
  have body : (x+t).2 = x.2 + t.2 := rfl
  rw [ternary_as_int]
  by_cases sel : i < r+1
  · have route : triRoute x.1.val t = some (i,triTest r i (encode false t.2)) := ite_eq_left sel
    rw [route,effect]
    simp only [ternaryValue,idx,sel,ite_true,body,slot_add p x.2 t.2 _ sel]
    exact tap_shift (q_options r i) (slot_lt p x.2 _ sel) (slot_lt false t.2 _ sel) _ _
  · have route : triRoute x.1.val t = none := ite_eq_right sel
    rw [route,effect]
    simp only [ternaryValue,idx,ite_eq_right sel]

theorem binary_identity (L r : Nat) [NeZero L] (p : Bool) (ts : List (Site L r)) :
    (Fourier.Spectrum.count (sites L r).elems (binaryBoard p) ts : Int) =
      deck binary L r binRoute (bmask L r ts) ts p := by
  let f := fun s v => bmask L r ts s * channels binary (binRoute s) v ts
  rw [bool_count]
  have h := sum_sites Target L r p f
  refine Eq.trans (sum_congr _ _ _ (fun x _ => binary_product p x ts)) (h.trans ?_)
  unfold deck
  apply sum_congr
  intro s _
  exact row_equation binary (binRoute s) r (fun t i a eq => (bin_domain s t i a eq).1) p ts _

theorem ternary_identity (L r : Nat) [NeZero L] (p : Bool) (ts : List (Site L r)) :
    (Fourier.Inversion.Three.count (sites L r).elems (fun x => (ternaryBoard p x).val) ts : Int) =
      deck ternary L r triRoute (fun _ => 1) ts p := by
  let f := fun s v => (1:Int) * channels ternary (triRoute s) v ts
  rw [nat_count]
  have h := sum_sites Tap L r p f
  refine Eq.trans (sum_congr _ _ _ ?_) (h.trans ?_)
  · intro x _
    have eq : (fun t => ((ternaryBoard p (x+t)).val : Int)) =
        fun t => effect ternary (encode p x.2) (triRoute x.1.val t) := funext (ternary_factor p x)
    unfold f channels
    rw [eq,Int.one_mul]
  · unfold deck
    apply sum_congr
    intro s _
    exact row_equation ternary (triRoute s) r (fun t i a eq => (tri_domain s t i a eq).1) p ts 1

end FiveSpots.Lower.Board

/-! Realize the private tests for both distinguishing offset lists. -/
namespace FiveSpots.Lower.Board

theorem bin_home {L r : Nat} [NeZero L] :
    ∀ t : Site L r, t.2 = 0 → t.1.val < 2*(r+1) →
      binRoute 0 t = some (t.1.val/2, fun b =>
        if t.1.val % 2 = 0 then 0 else if b then 1 else 0) := by
  intro t zero active
  have lt : t.1.val/2 < r+1 := by omega
  have test : binTest r t.1.val (encode false t.2) = target t.1.val := by
    funext b
    simp only [binTest,zero,slot_zero _ lt,Bool.xor_false]
    have small := target_small t.1.val b
    unfold back
    rcases q_options r (t.1.val/2) with h|h <;> rw [h] <;> omega
  simp only [binRoute,Nat.zero_add,Nat.mod_eq_of_lt t.1.isLt,ite_eq_left active,test]
  rfl

theorem tri_home {L r : Nat} [NeZero L] (dl : r+1 < L) :
    ∀ i, i < r+1 → ∀ a, a ∈ (triple (if i<r then 3 else 5)).tests →
      ∃ t : Site L r, t.1.val = i ∧ triRoute 0 t = some (i,a) := by
  intro i hi a ha
  have il : i < L := Nat.lt_trans hi dl
  have realize (v : Body r) (h : triTest r i (encode false v) = a) :
      ∃ t : Site L r, t.1.val = i ∧ triRoute 0 t = some (i,a) := by
    refine ⟨(⟨i,il⟩,v),rfl,?_⟩
    simp only [triRoute,Nat.zero_add,Nat.mod_eq_of_lt il,ite_eq_left hi,h]
  change a ∈ [⟨0,1⟩,⟨0,1⟩,⟨qsize r i-1,0⟩] at ha
  have ordinary : triTest r i (encode false (0 : Body r)) = ⟨0,1⟩ := by
    simp only [triTest,slot_zero _ hi,Bool.false_eq_true,ite_false]
    rcases q_options r i with h|h <;> rw [h] <;> rfl
  rcases List.mem_cons.mp ha with rfl|ha
  · exact realize 0 ordinary
  rcases List.mem_cons.mp ha with rfl|ha
  · exact realize 0 ordinary
  have h := List.mem_singleton.mp ha
  obtain ⟨v,hv⟩ := slot_one i hi
  apply realize v
  simp only [triTest,hv,Bool.false_eq_true,ite_false,h]
  rcases q_options r i with e|e <;> rw [e] <;> rfl

end FiveSpots.Lower.Board

/-!
The exact three distinct offsets per channel used in the v1.0 manuscript.
The next residue is incremented cyclically, even in rank one.
-/
namespace FiveSpots.Lower.Board
open Fourier.Inversion
variable {L r : Nat} [NeZero L]

def residueMask (r : Nat) (f : Nat → Bool) : Body r :=
  (fun j => (false, if f j.val then 1 else 0), if f r then 1 else 0)

theorem slot_mask (f : Nat → Bool) (i : Nat) (h : i < r+1) :
    slot (encode false (residueMask r f)) i = (false, if f i then 1 else 0) := by
  induction r generalizing i f with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    cases e : f 0 <;> simp only [residueMask,encode_zero,slot,e] <;> rfl
  | succ r ih =>
    cases i with
    | zero =>
      cases e : f 0 <;> simp only [residueMask,encode_succ,slot,Fin.val_zero,e] <;> rfl
    | succ i => exact ih (fun j => f (j+1)) i (by omega)

def unitBody (r j : Nat) : Body r := residueMask r (fun i => decide (i=j))
def neighbor (r i : Nat) : Nat := if i < r then i+1 else 0

theorem slot_unit (i j : Nat) (h : i < r+1) :
    slot (encode false (unitBody r j)) i = (false,if i=j then 1 else 0) := by
  simp only [unitBody,slot_mask _ _ h,decide_eq_true_eq]

theorem unit_ne_zero (i : Nat) (h : i < r+1) : unitBody r i ≠ 0 := by
  intro eq
  have e := slot_unit i i h
  rw [eq,slot_zero i h] at e
  simp at e

theorem different (hr : 1 ≤ r) (i : Nat) (h : i < r+1) :
    neighbor r i < r+1 ∧ i ≠ neighbor r i := by
  unfold neighbor
  split <;> omega

def paperBlock (L r : Nat) [NeZero L] (i : Nat) : List (Site L r) :=
  let s := Fin.ofNat L i
  [(s,0),(s,unitBody r (neighbor r i)),(s,unitBody r i)]

def paperOffsets (L r : Nat) [NeZero L] :=
  (List.range (r+1)).flatMap (paperBlock L r)

theorem block_selector (dl : r+1 < L) (i : Nat) (h : i < r+1)
    (t : Site L r) (ht : t ∈ paperBlock L r i) : t.1.val = i := by
  have idx : (Fin.ofNat L i).val = i := (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  simp only [paperBlock,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> exact idx

theorem block_distinct (L : Nat) [NeZero L] (hr : 1 ≤ r) (i : Nat) (h : i < r+1) :
    (paperBlock L r i).Nodup := by
  obtain ⟨lt,ne⟩ := different hr i h
  have diff : unitBody r (neighbor r i) ≠ unitBody r i := by
    intro eq
    have e := slot_unit i (neighbor r i) h
    rw [eq,slot_unit i i h] at e
    simp [ne] at e
  simp [paperBlock,(unit_ne_zero i h).symm,(unit_ne_zero _ lt).symm,diff]

theorem paper_distinct (hr : 1 ≤ r) (dl : r+1 < L) : (paperOffsets L r).Nodup := by
  have aux (xs : List Nat) (nd : xs.Nodup) (lt : ∀ i, i ∈ xs → i < r+1) :
      (xs.flatMap (paperBlock L r)).Nodup := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      obtain ⟨miss,tailnd⟩ := List.nodup_cons.mp nd
      have il := lt i (by simp)
      have rest := fun j hj => lt j (List.mem_cons_of_mem _ hj)
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨block_distinct L hr i il,ih tailnd rest,?_⟩
      intro a ha b hb eq
      obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
      have ai := block_selector dl i il a ha
      rw [eq,block_selector dl j (rest j hj) b hb] at ai
      exact miss (ai ▸ hj)
  exact aux _ List.nodup_range (fun _ h => List.mem_range.mp h)

def wanted (r i : Nat) : List (Nat × Tap) :=
  (triple (qsize r i)).tests.map (fun a => (i,a))

theorem wanted_list (r : Nat) : (List.range (r+1)).flatMap (wanted r) = testTri r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have eq : (fun i => wanted (r+1) i.succ) = fun i => (wanted r i).map advance := by
      funext i
      simp only [wanted,qsize,Nat.succ_lt_succ_iff,List.map_map]
      rfl
    rw [eq,← List.map_flatMap,ih]
    rfl
theorem block_reads (hr : 1 ≤ r) (dl : r+1 < L) (i : Nat) (h : i < r+1) :
    (paperBlock L r i).map (triRoute 0) = (wanted r i).map some := by
  have ne := (different hr i h).2
  have idx : (Fin.ofNat L i).val = i := (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  simp only [paperBlock,List.map_cons,List.map_nil,triRoute,idx,Nat.zero_add,
    Nat.mod_eq_of_lt (Nat.lt_trans h dl),ite_eq_left h,triTest,slot_zero i h,
    slot_unit i _ h,ite_eq_right ne,ite_true,wanted]
  rcases q_options r i with eq|eq <;> rw [eq] <;> rfl

theorem assign_match {A X Y : Type} (f : X → Option (Nat × A)) (g : Y → Option (Nat × A))
    (base : List (Channel A)) (xs : List X) (ys : List Y) (same : xs.map f = ys.map g) :
    assign f base xs = assign g base ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj same
      rw [assign,assign,a,ih ys b]

/-- The uncentred difference for the paper's actual list, with no repeated offsets. -/
theorem paper_ternary_gap (hr : 1 ≤ r) (dl : r+1 < L) :
    (paperOffsets L r).Nodup ∧ (paperOffsets L r).length = 3*r+3 ∧
    (Three.count (sites L r).elems (fun x => (ternaryBoard false x).val) (paperOffsets L r) : Int) -
    (Three.count (sites L r).elems (fun x => (ternaryBoard true x).val) (paperOffsets L r) : Int) =
        (-2 : Int)^(r+1) := by
  have hm : (paperOffsets L r).map (triRoute 0) = (testTri r).map some := by
    rw [paperOffsets,← wanted_list,List.map_flatMap,List.map_flatMap]
    have aux (xs : List Nat) (lt : ∀ i, i ∈ xs → i < r+1) :
        xs.flatMap (fun i => (paperBlock L r i).map (triRoute 0)) =
          xs.flatMap (fun i => (wanted r i).map some) := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        rw [List.flatMap_cons,List.flatMap_cons,block_reads hr dl i (lt i (by simp)),
          ih (fun j hj => lt j (List.mem_cons_of_mem _ hj))]
    exact aux _ (fun _ h => List.mem_range.mp h)
  refine ⟨paper_distinct hr dl,?_,?_⟩
  · have eq := congrArg List.length hm
    rw [List.length_map,List.length_map] at eq
    have len : (testTri r).length = 3*(r+1) := (query_length _).trans (ternary_witness r).1
    omega
  · have base := (assign_match _ _ (initial Tap r) _ _ hm).trans
      (base_queries triple rfl rfl r some (fun _ _ => rfl))
    rw [ternary_identity,ternary_identity]
    refine ternary_separates L r dl triRoute _ base (fun t => t.1.val) ?_
      (fun s _ t _ n a he => (tri_domain s t n a he).2.1)
    intro t ht
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp ht
    have lt := List.mem_range.mp hi
    rw [block_selector dl i lt t mem]
    exact lt

end FiveSpots.Lower.Board

/-! Exact separation and failures below the proposed thresholds. -/
namespace FiveSpots.Lower.Board
open Fourier Fourier.Inversion
variable {L r : Nat} [NeZero L]

theorem binary_gap (dl : 2*(r+1) < L) :
    ∃ ts : List (Site L r), ts.length = 2*r+2 ∧
      Spectrum.count (sites L r).elems (binaryBoard false) ts = 1 ∧
      Spectrum.count (sites L r).elems (binaryBoard true) ts = 0 := by
  obtain ⟨ts,len,h0,h1⟩ := binary_witness_sites dl binRoute bin_home
  refine ⟨ts,by omega,?_⟩
  rw [← binary_identity] at h0 h1
  omega

theorem ternary_gap (dl : r+1 < L) :
    ∃ ts : List (Site L r), ts.length = 3*r+3 ∧
      (Three.count (sites L r).elems (fun x => (ternaryBoard false x).val) ts : Int) -
      (Three.count (sites L r).elems (fun x => (ternaryBoard true x).val) ts : Int) =
        (-2 : Int)^(r+1) := by
  obtain ⟨ts,len,gap⟩ := ternary_witness_sites dl triRoute (tri_home dl)
    (fun s _ t n a he => (tri_domain s t n a he).2.1)
  refine ⟨ts,by omega,?_⟩
  rw [ternary_identity,ternary_identity]
  exact gap

theorem binary_hard (dl : 2*(r+1)<L) : BinHard (sites L r) r := by
  refine ⟨binaryBoard false,binaryBoard true,?_,?_⟩
  · intro ts _ ht
    apply Int.ofNat_inj.mp
    rw [binary_identity,binary_identity]
    exact binary_deck L r binRoute (bmask L r ts) ts (fun s _ => bin_valid s ts) (by omega)
  · rintro ⟨t,ht⟩
    obtain ⟨ts,_,h0,h1⟩ := binary_gap dl
    have eq := bool_shift (sites L r) t ht ts
    omega

theorem ternary_hard (hr : 1 ≤ r) (dl : r+1<L) : TriHard (sites L r) r := by
  refine ⟨ternaryBoard false,ternaryBoard true,?_,?_⟩
  · intro ts _ ht
    apply Int.ofNat_inj.mp
    rw [ternary_identity,ternary_identity]
    exact ternary_deck L r triRoute (fun _ => 1) ts (fun s _ => tri_valid s ts) (by omega)
  · rintro ⟨t,ht⟩
    obtain ⟨_,_,gap⟩ := paper_ternary_gap hr dl
    have eq := nat_shift (sites L r) (b := fun x => (ternaryBoard false x).val)
      (c := fun x => (ternaryBoard true x).val) t (fun x => congrArg Fin.val (ht x)) (paperOffsets L r)
    rw [eq,Int.sub_self] at gap
    have nz (n : Nat) : (-2:Int)^n ≠ 0 := by
      induction n with
      | zero => decide
      | succ n ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by decide)
    exact nz _ gap.symm

end FiveSpots.Lower.Board

/-!
The worst-case order is attained. State this without a supremum over types:
at most the given order for every group of rank r, with one group of
exact rank r on which those orders are the least possible.
-/
namespace FiveSpots
open Fourier Fourier.Gluing.Decomp Fourier.Inversion Lower.Board

def ExactRank (Z : Type) [Ab Z] (r : Nat) : Prop :=
  RankBound Z r ∧ ∀ n : Nat, n < r → ¬ RankBound Z n

def BinarySuffices {Z : Type} [Ab Z] (l : Listing Z) (k : Nat) : Prop :=
  ∀ b c : Z → Bool, Spectrum.SameCounts l.elems k b c →
    ∃ t : Z, ∀ x : Z, b x = c (t+x)

def TernarySuffices {Z : Type} [Ab Z] (l : Listing Z) (k : Nat) : Prop :=
  ∀ b c : Z → Fin 3, Three.SameData l.elems k (fun x => (b x).val) (fun x => (c x).val) →
    ∃ t : Z, ∀ x : Z, b x = c (t+x)

def UpperBounds (r : Nat) : Prop :=
  ∀ (Z : Type) [Ab Z] (l : Listing Z), RankBound Z r →
    BinarySuffices l (2*r+2) ∧ TernarySuffices l (3*r+3)

def Attains {Z : Type} [Ab Z] (l : Listing Z) (r : Nat) : Prop :=
  ExactRank Z r ∧
  (∀ k : Nat, BinarySuffices l k ↔ 2*r+2 ≤ k) ∧
  (∀ k : Nat, TernarySuffices l k ↔ 3*r+3 ≤ k)

def CommonMaximum (r : Nat) : Prop :=
  ∃ (Z : Type) (a : Ab Z) (l : Listing Z), @Attains Z a l r

theorem attained {Z : Type} [Ab Z] {l : Listing Z} {r : Nat}
    (upper : UpperBounds r) (exactR : ExactRank Z r)
    (bh : BinHard l r) (th : TriHard l r) : Attains l r := by
  obtain ⟨bTop,tTop⟩ := upper Z l exactR.1
  refine ⟨exactR,?_,?_⟩
  · intro k
    constructor
    · intro ok
      apply Classical.byContradiction
      intro small
      obtain ⟨b,c,same,ne⟩ := bh
      exact ne (ok b c (fun ts pos le => same ts pos (by omega)))
    · intro ge b c same
      exact bTop b c (fun ts pos le => same ts pos (by omega))
  · intro k
    constructor
    · intro ok
      apply Classical.byContradiction
      intro small
      obtain ⟨b,c,same,ne⟩ := th
      exact ne (ok b c (fun ts pos le => same ts pos (by omega)))
    · intro ge b c same
      exact tTop b c (fun ts pos le => same ts pos (by omega))

theorem upper_from_model {R : Type} [Coeff R] [OfNat R 1] [Law R]
    (K : Scalars R) (r : Nat) (hr : 1 ≤ r) : UpperBounds r := by
    intro Z a l bound
    constructor
    · intro b c same
      exact Cyclic.positive_from_scalars K l hr bound same
    · intro b c same
      obtain ⟨t,h⟩ := Three.natural_from_scalars K l hr bound same
      exact ⟨t,fun x => Fin.ext (h x)⟩

theorem family_from_scalars {R : Type} [Coeff R] [OfNat R 1] [Law R]
    (K : Scalars R) (r L : Nat) [NeZero L] (hr : 1 ≤ r) (dl : 2*(r+1) < L)
    (co : Nat.Coprime L 30) : Attains (sites L r) r := by
  have hard := binary_hard dl
  have exactR := exact_rank K r L hr co hard
  exact attained (upper_from_model K r hr) exactR hard (ternary_hard hr (by omega))

theorem full_from_scalars {R : Type} [Coeff R] [OfNat R 1] [Law R]
    (K : Scalars R) (r : Nat) (hr : 1 ≤ r) : UpperBounds r ∧ CommonMaximum r := by
  obtain ⟨L,dl,co⟩ := choose_L r
  letI : NeZero L := ⟨by omega⟩
  exact ⟨upper_from_model K r hr,Site L r,inferInstance,sites L r,
    family_from_scalars K r L hr dl co⟩

end FiveSpots

/-!
Specialize the scalar interface to the complex numbers. This removes the last abstract
scalar hypotheses from both the bounds and the common attainment theorem.
-/
set_option autoImplicit false
noncomputable section

namespace FiveSpotsComplex
open FiveSpots.Fourier
open FiveSpots.Fourier.Gluing.Decomp
open FiveSpots.Fourier.Inversion
open scoped ComplexConjugate

local instance complexCoeff : FiveSpots.Coeff ℂ where
  toAdd := inferInstance
  toZero := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  assoc := add_assoc
  comm := add_comm
  zero_add := zero_add
  neg_add := neg_add_cancel
  mul_comm := mul_comm
  distrib := add_mul

local instance complexLaw : Law ℂ where
  assoc := mul_assoc
  one := one_mul
  cancel h he := mul_left_cancel₀ h he

theorem nat_as_sum (n : ℕ) : FiveSpots.mulN (1 : ℂ) n = (n : ℂ) := by
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => rw [FiveSpots.mulN, ih, Nat.cast_succ]

theorem power_eq (z : ℂ) (n : ℕ) : power z n = z ^ n := by
  induction n with
  | zero => exact (pow_zero z).symm
  | succ n ih => rw [power, ih, pow_succ, mul_comm]

/-- The norm squared is nonnegative, so if its m-th power is one
then it is one. -/
theorem unit_of_power {z : ℂ} {m : ℕ} (hm : m ≠ 0)
    (h : z ^ m * conj (z ^ m) = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.ofReal_eq_one, map_pow] at h
  rw [Complex.mul_conj, Complex.ofReal_eq_one]
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) hm).mp h

theorem unit_roots (m : ℕ) (pos : 0 < m) (a : ℂ) (ha : a * conj a = 1) :
    ∃ z : ℂ, z * conj z = 1 ∧ power z m = a := by
  have hm : m ≠ 0 := Nat.ne_of_gt pos
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at ha
    exact zero_ne_one ha
  let z := Complex.exp (Complex.log a / m)
  have hz : z ^ m = a := by
    unfold z
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hmc, Complex.exp_log ha0]
  exact ⟨z, unit_of_power hm (by rw [hz]; exact ha), (power_eq z m).trans hz⟩

theorem nontrivial_roots (m : ℕ) (gt : 1 < m) :
    ∃ z : ℂ, z * conj z = 1 ∧ z ≠ 1 ∧ power z m = 1 := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one gt)
  have h := Complex.isPrimitiveRoot_exp m hm
  refine ⟨_, ?_, h.ne_one gt, (power_eq _ _).trans h.pow_eq_one⟩
  apply unit_of_power hm
  rw [h.pow_eq_one, map_one, one_mul]

def complexScalars : Scalars ℂ where
  char m n eq := Nat.cast_injective (R := ℂ)
    ((nat_as_sum m).symm.trans (eq.trans (nat_as_sum n)))
  div a b ha := ⟨b / a, mul_div_cancel₀ b ha⟩
  bar := starRingEnd ℂ
  zero := map_zero (starRingEnd ℂ)
  add a b := map_add (starRingEnd ℂ) a b
  mul a b := map_mul (starRingEnd ℂ) a b
  invol a := starRingEnd_self_apply a
  one := map_one (starRingEnd ℂ)
  roots := unit_roots
  rich := nontrivial_roots

/-- Binary reconstruction at order 2r+2 on a finite abelian group with
a generating list of length at most r, for r at least two. -/
theorem binary_upper {Z : Type} [FiveSpots.Ab Z] {b c : Z → Bool} {r : ℕ}
    (L : Listing Z) (rank : 2 ≤ r) (bound : RankBound Z r)
    (same : Spectrum.SameCounts L.elems (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) :=
  upper_from_scalars complexScalars L rank bound same


/-- Four observations suffice on every finite cyclic group. -/
theorem cyclic_four {Z : Type} [FiveSpots.Ab Z] {b c : Z → Bool}
    (L : Listing Z) (bound : RankBound Z 1)
    (same : Spectrum.SameCounts L.elems 4 b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) :=
  FiveSpots.Fourier.Inversion.Cyclic.four_from_scalars complexScalars L bound same

/-- The binary upper implication of Five-Spots v1.0, all positive ranks. -/
theorem binary_all_ranks {Z : Type} [FiveSpots.Ab Z] {b c : Z → Bool} {r : ℕ}
    (L : Listing Z) (rank : 1 ≤ r) (bound : RankBound Z r)
    (same : Spectrum.SameCounts L.elems (2*r+2) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) :=
  FiveSpots.Fourier.Inversion.Cyclic.positive_from_scalars complexScalars L rank bound same

/-- Cumulative product sums suffice for arbitrary natural-valued signals. -/
theorem natural_all_ranks {Z : Type} [FiveSpots.Ab Z] {b c : Z → ℕ} {r : ℕ}
    (L : Listing Z) (rank : 1 ≤ r) (bound : RankBound Z r)
    (same : Three.SameData L.elems (3*r+3) b c) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) :=
  Three.natural_from_scalars complexScalars L rank bound same

/-- The three-valued specialization keeps the numerical product convention. -/
theorem ternary_all_ranks {Z : Type} [FiveSpots.Ab Z] {b c : Z → Fin 3} {r : ℕ}
    (L : Listing Z) (rank : 1 ≤ r) (bound : RankBound Z r)
    (same : Three.SameData L.elems (3*r+3) (fun x => (b x).val) (fun x => (c x).val)) :
    ∃ t : Z, ∀ x : Z, b x = c (t+x) := by
  obtain ⟨t,h⟩ := natural_all_ranks L rank bound same
  exact ⟨t,fun x => Fin.ext (h x)⟩

/-- Both thresholds on the same group, for any sufficiently large
selector size coprime to 30. -/
theorem common_family (r L : Nat) [NeZero L] (hr : 1 ≤ r)
    (dl : 2*(r+1) < L) (co : Nat.Coprime L 30) :
    FiveSpots.Attains (FiveSpots.Lower.Board.sites L r) r :=
  FiveSpots.family_from_scalars complexScalars r L hr dl co

/-- Five-Spots v1.0. For every positive rank, the two orders suffice
universally. A single group at that rank attains both thresholds. -/
theorem five_spots (r : Nat) (hr : 1 ≤ r) :
    FiveSpots.UpperBounds r ∧ FiveSpots.CommonMaximum r :=
  FiveSpots.full_from_scalars complexScalars r hr

end FiveSpotsComplex
end

#check @FiveSpotsComplex.cyclic_four
#print axioms FiveSpotsComplex.cyclic_four
#check @FiveSpotsComplex.binary_all_ranks
#print axioms FiveSpotsComplex.binary_all_ranks
#check @FiveSpotsComplex.natural_all_ranks
#print axioms FiveSpotsComplex.natural_all_ranks
#check @FiveSpotsComplex.ternary_all_ranks
#print axioms FiveSpotsComplex.ternary_all_ranks
#check @FiveSpots.Lower.Board.paper_ternary_gap
#print axioms FiveSpots.Lower.Board.paper_ternary_gap
#check @FiveSpotsComplex.common_family
#print axioms FiveSpotsComplex.common_family
#check @FiveSpotsComplex.five_spots
#print axioms FiveSpotsComplex.five_spots
