module

public import J2.ThreeNinetyOne.Eleven.SingleCollect

/-! # Removing terms above the comparison scale before the next multiplication -/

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

def discard (gs : List (ℕ × ℕ)) (m : ℕ) (c : ℤ) : Bool :=
  m != 1 && (c%7 == 0 || gs.any (fun g => m != g.1 && m%g.1 == 0))

def prune (gs : List (ℕ × ℕ)) (r : Expansion) : Expansion :=
  { r with ref := r.ref.filter fun t => !(discard gs t.1 t.2) }

variable (fr : Scale O σ d n x gs) {r : Expansion}

include fr in
theorem Scale.discarded {c' : ℤ} (he : discard gs m c' = true) :
    Red O (d*((c':K)*Check.value σ m)) 0 := by
  simp only [discard,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq,
    List.any_eq_true] at he
  rcases he with ⟨hm,hc|⟨g,hg,hne,hd⟩⟩
  · rw [← mul_assoc]
    simpa only [mul_zero] using
      (fr.constant (Int.dvd_of_emod_eq_zero hc)).mul (red_monomial fr.small hm)
  rw [mul_left_comm d]
  simpa only [mul_zero] using (Red.int O c').mul
    (fr.multiple (fr.gen g hg).2 (Nat.dvd_of_mod_eq_zero hd) hne)

include fr in
theorem Scale.prune_eq (l : Check.Sum) :
    Red O (d*(Check.eval σ l -
      Check.eval σ (l.filter fun t => !(discard gs t.1 t.2)))) 0 := by
  induction l with
  | nil =>
    simp only [List.filter_nil,sub_self,mul_zero]
    exact Red.zero O
  | cons t l ih =>
    obtain ⟨m,c⟩ := t
    rw [List.filter_cons,Check.eval]
    simp only
    split
    · rw [Check.eval,add_sub_add_left_eq_sub]
      exact ih
    next h =>
      have he : discard gs m c = true := by
        cases hh : discard gs m c <;> simp [hh] at h ⊢
      rw [add_sub_assoc,mul_add]
      simpa only [add_zero] using (fr.discarded he).add ih

theorem origin_filter (gs : List (ℕ × ℕ)) (l : Check.Sum) :
    origin (l.filter fun t => !(discard gs t.1 t.2)) = origin l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨m,c⟩ := t
    rw [List.filter_cons,origin]
    by_cases hm : m = 1
    · simp [hm,discard,origin] at ih ⊢
      exact ih
    simp only
    split
    · simp only [origin,ih,hm,↓reduceIte]
    simp only [zero_add,ih]

variable {fr}

theorem Follows.prune (h : Follows fr r a) : Follows fr (Single.prune gs r) a := by
  obtain ⟨ha,hr,_,hx,hu⟩ := h
  refine ⟨ha,?_,_,hx,?_⟩
  · have he := red_origin fr.small (Single.prune gs r).ref
    dsimp only [Single.prune] at he
    rw [origin_filter,(red_origin fr.small r.ref).eq hr rfl] at he
    exact he
  have ht := hu.add (fr.prune_eq r.ref)
  rw [add_zero] at ht
  convert ht using 1
  simp only [Single.prune]
  ring

structure Cut (gs : List (ℕ × ℕ)) where
  out : Expansion

instance : Add (Cut gs) := ⟨fun a b => ⟨a.out+b.out⟩⟩
instance : Sub (Cut gs) := ⟨fun a b => ⟨a.out-b.out⟩⟩
instance : Mul (Cut gs) := ⟨fun a b => ⟨prune gs (a.out*b.out)⟩⟩
instance : NatCast (Cut gs) := ⟨fun i => ⟨(i:Expansion)⟩⟩

theorem Scale.cut [CharP (ResidueField O) 7] (fr : Scale O σ d n x gs) :
    Rules (fun a : Cut gs => Follows fr a.out) :=
  ⟨fr.num,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => (h.mul h').prune⟩

end Single

end J2.ThreeNinetyOne.Eleven
