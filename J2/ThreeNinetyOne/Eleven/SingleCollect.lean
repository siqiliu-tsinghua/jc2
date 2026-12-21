module

public import J2.ThreeNinetyOne.Eleven.SingleExpansion

/-! # Collecting the surviving monomials in a scaled sparse expansion -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

theorem red_monomial (hs : ∀ i, Red O (σ i) 0) (hm : m ≠ 1) :
    Red O (Check.value σ m) 0 := by
  rw [Check.value]
  split
  · exact Red.zero O
  next hn =>
    have hr (l : List ℕ) (hl : l ≠ []) : Red O (l.map σ).prod 0 := by
      induction l with
      | nil => contradiction
      | cons i l ih =>
        rw [List.map_cons,List.prod_cons]
        by_cases h : l = []
        · simpa only [h,List.map_nil,List.prod_nil,mul_one] using hs i
        simpa only [mul_zero] using (hs i).mul (ih h)
    apply hr
    rw [Ne,Nat.primeFactorsList_eq_nil]
    exact not_or.mpr ⟨hn,hm⟩

def origin : Check.Sum → ℤ
  | [] => 0
  | (m,c)::l => (if m = 1 then c else 0)+origin l

theorem red_origin (hs : ∀ i, Red O (σ i) 0) (l : Check.Sum) :
    Red O (Check.eval σ l) (origin l) := by
  induction l with
  | nil => simpa [Check.eval,origin] using Red.zero O
  | cons t l ih =>
    obtain ⟨m,c⟩ := t
    rw [Check.eval,origin,Int.cast_add]
    refine Red.add ?_ ih
    split
    next hm =>
      rw [hm,Check.value_one,mul_one]
      exact Red.int O c
    next hm =>
      simpa only [Int.cast_zero,mul_zero] using (Red.int O c).mul (red_monomial hs hm)

def readTerm (gs : List (ℕ × ℕ)) (m : ℕ) (a : ℤ) : Option Word :=
  if m = 1 then if 7 ∣ a then some (scaleWord (a/7) (Tangent.axis 0)) else none
  else if 7 ∣ a then some (lit 0)
  else match gs.find? (fun g => decide (g.1 ∣ m)) with
    | none => none
    | some g => some (if m = g.1 then scaleWord a (Tangent.axis g.2) else lit 0)

def readTerms (gs : List (ℕ × ℕ)) : Check.Sum → Option Word
  | [] => some (lit 0)
  | (m,c)::l => (readTerm gs m c).bind fun t =>
      (readTerms gs l).map (Check.Packed.plus t)

def Expansion.finalRow (gs : List (ℕ × ℕ)) (r : Expansion) : Word :=
  Check.Packed.plus r.lin ((readTerms gs r.ref).getD (lit 0))

def Expansion.checked (gs : List (ℕ × ℕ)) (r : Expansion) : Prop :=
  (readTerms gs r.ref).isSome = true ∧ (r.finalRow gs).2 < base

instance (gs : List (ℕ × ℕ)) (r : Expansion) : Decidable (r.checked gs) := by
  unfold Expansion.checked
  infer_instance

variable (fr : Scale O σ d n x gs) {r : Expansion} {w' : Word} {c' : ℤ}

include fr in
theorem Scale.constant (ha : 7 ∣ c') :
    Red O (d*(c':K)) (((c'/7:ℤ):ResidueField O)*x 0) := by
  have hm := congrArg (Int.cast : ℤ → K) (Int.ediv_mul_cancel ha)
  rw [Int.cast_mul,Int.cast_ofNat] at hm
  convert (Red.int O (c'/7)).mul fr.seven using 1
  rw [← hm]
  ring

include fr in
theorem Scale.multiple {j : ℕ} (hs : Red O (d*Check.value σ j) (x i))
    (hj : j ∣ m) (hm : m ≠ j) : Red O (d*Check.value σ m) 0 := by
  obtain ⟨a,rfl⟩ := hj
  have ha : a ≠ 1 := fun h => hm (by rw [h,mul_one])
  rw [Check.value_mul,← mul_assoc]
  simpa only [mul_zero] using hs.mul (red_monomial fr.small ha)

variable [CharP (ResidueField O) 7]

include fr in
theorem Scale.term (ht : readTerm gs m c' = some w') :
    ∃ y, Packs n x w' y ∧ Red O (d*((c':K)*Check.value σ m)) y := by
  unfold readTerm at ht
  split at ht
  next hm =>
    split at ht
    next hd =>
      cases ht
      rw [hm,Check.value_one,mul_one]
      exact ⟨_,(Packs.axis x fr.pos).scale _,fr.constant hd⟩
    contradiction
  next hm =>
    split at ht
    next hd =>
      cases ht
      refine ⟨0,Packs.zero _ _,?_⟩
      rw [← mul_assoc]
      simpa only [mul_zero] using (fr.constant hd).mul (red_monomial fr.small hm)
    next =>
      split at ht
      · contradiction
      next g hg =>
        have hd := List.find?_some hg
        simp only [decide_eq_true_eq] at hd
        obtain ⟨hi,hv⟩ := fr.gen g (List.mem_of_find?_eq_some hg)
        cases ht
        rw [mul_left_comm d]
        split
        next he =>
          rw [he]
          exact ⟨_,(Packs.axis x hi).scale _,(Red.int O _).mul hv⟩
        next he =>
          refine ⟨0,Packs.zero _ _,?_⟩
          simpa only [mul_zero] using (Red.int O c').mul (fr.multiple hv hd he)

include fr in
theorem Scale.terms {l : Check.Sum} (ht : readTerms gs l = some w') :
    ∃ y, Packs n x w' y ∧ Red O (d*Check.eval σ l) y := by
  induction l generalizing w' with
  | nil =>
    cases ht
    exact ⟨_,Packs.zero _ _,by rw [Check.eval,mul_zero]; exact Red.zero O⟩
  | cons t l ih =>
    obtain ⟨m,c⟩ := t
    rw [readTerms,Option.bind_eq_some_iff] at ht
    obtain ⟨u,hu,he⟩ := ht
    rw [Option.map_eq_some_iff] at he
    obtain ⟨v,hv,rfl⟩ := he
    obtain ⟨_,ha,hr⟩ := fr.term hu
    obtain ⟨_,hb,hs⟩ := ih hv
    rw [Check.eval,mul_add]
    exact ⟨_,ha.add hb,hr.add hs⟩

variable {fr}

theorem Follows.vanish (h : Follows fr r 0) (hc : r.checked gs) :
    Packs n x (r.finalRow gs) 0 := by
  obtain ⟨_,_,y,hy,hr⟩ := h
  have hg : readTerms gs r.ref = some ((readTerms gs r.ref).getD (lit 0)) := by
    have hv := hc.1
    cases ht : readTerms gs r.ref <;> simp [ht] at hv ⊢
  obtain ⟨_,ha,ht⟩ := fr.terms hg
  have hv := hy.add ha
  have he := (hr.add ht).of_eq_zero (by ring)
  rwa [he] at hv

open Check.LinearMod

def matrix (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) : Table :=
  fun i j => Tangent.digit ((f i).finalRow gs) j

theorem checked_kernel (f : ℕ → Expansion) (h : ∀ i < n, Follows fr (f i) 0)
    (hc : ∀ i : Fin n, (f i).checked gs) (a b : ℕ → ℕ)
    (he : ∀ i j : Fin n, (matrix gs f i j-packed b i j) % 7 = 0)
    (hinv : ∀ i j : Fin n, (product n (packed a) (packed b) i j-identity i j) % 7 = 0) :
    ∀ i < n, x i = 0 := by
  refine injective (p:=7) he hinv ?_
  intro i hi
  have hu := hc ⟨i,hi⟩
  have hv := ((h i hi).vanish hu).read hu.2
  simpa only [action,matrix,Int.cast_natCast] using hv

end Single

end J2.ThreeNinetyOne.Eleven
