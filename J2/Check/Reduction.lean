module

public import J2.Check.Facts
public import J2.Good.Root

/-! # Reading coefficients of an integral model from a checked book

A list of known residues is also a list of available factors. Repeating
an entry permits powers of the corresponding coefficient. Every accepted
evaluation yields a witness in the valuation ring.
-/

@[expose] public section
noncomputable section
namespace J2.Check
open IsLocalRing Good

abbrev Values := List (ℕ × ℕ)

def factorAt : Values → ℕ → Option ℕ
  | [], m => if m = 1 then some 1 else none
  | (x,r)::l, m =>
    if m % x = 0 then (factorAt l (m/x)).map (r * ·) else factorAt l m

def evalAt (l : Values) : Sum → Option ℤ
  | [] => some 0
  | (m,a)::t => do
    let n ← factorAt l m
    let v ← evalAt l t
    return a*n+v

def fits (p : ℕ) (l : Values) (db : Book) (x y : ℕ) : Bool :=
  let f := lookup x db
  f.1 % p != 0 &&
    match evalAt l f.2 with
    | none => false
    | some a => (a-(f.1:ℤ)*y) % (p:ℤ) == 0

variable {K : Type*} [Field K] {A : ValuationSubring K} {σ : ℕ → K}
  {p m n x y : ℕ} {db : Book} {l r : Values} {s : Sum} {a : ℤ}

def Known (A : ValuationSubring K) (σ : ℕ → K) (l : Values) : Prop :=
  ∀ x y, (x,y) ∈ l → Red A (value σ x) y

theorem Known.append (h : Known A σ l) (g : Known A σ r) : Known A σ (l++r) :=
  fun x y he => (List.mem_append.mp he).elim (h x y) (g x y)

theorem Known.factor (h : Known A σ l) (he : factorAt l m = some n) :
    Red A (value σ m) n := by
  induction l generalizing m n with
  | nil =>
    simp only [factorAt] at he
    split at he
    · rename_i hm
      rw [hm,value_one,← Option.some.inj he,Nat.cast_one]
      exact Red.one _
    contradiction
  | cons u l ih =>
    obtain ⟨x,r⟩ := u
    have hg : Known A σ l := fun _ _ ht => h _ _ (List.mem_cons_of_mem _ ht)
    rw [factorAt] at he
    split at he
    · rename_i hd
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp he
      have hh := (h x r List.mem_cons_self).mul (ih hg hb)
      rw [← value_mul,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd),← Nat.cast_mul] at hh
      exact hh
    · exact ih hg he

theorem Known.eval (h : Known A σ l) (he : evalAt l s = some a) :
    Red A (Check.eval σ s) a := by
  induction s generalizing a with
  | nil =>
    rw [evalAt] at he
    rw [← Option.some.inj he,Int.cast_zero,Check.eval]
    exact Red.zero _
  | cons t s ih =>
    obtain ⟨m,c⟩ := t
    cases hn : factorAt l m with
    | none => simp [evalAt,hn] at he
    | some n =>
      cases hb : evalAt l s with
      | none => simp [evalAt,hn,hb] at he
      | some b =>
        simp [evalAt,hn,hb] at he
        subst a
        rw [Check.eval,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        exact ((Red.int _ _).mul (h.factor hn)).add (ih hb)

theorem Known.read [CharP (ResidueField A) p] (h : Known A σ l) (g : Holds σ db)
    (he : fits p l db x y = true) : Red A (value σ x) y := by
  rw [fits,Bool.and_eq_true,bne_iff_ne] at he
  obtain ⟨hn,he⟩ := he
  split at he
  · contradiction
  rename_i v hv
  rw [beq_iff_eq] at he
  refine (h.eval hv).solve (Red.nat A (lookup x db).1) ?_ (g.lookup x).symm ?_
  · rw [Ne,CharP.cast_eq_zero_iff _ p]
    exact fun hd => hn (Nat.mod_eq_zero_of_dvd hd)
  · have hh := (CharP.intCast_eq_zero_iff (ResidueField A) p _).mpr
      (Int.dvd_of_emod_eq_zero he)
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,sub_eq_zero] at hh
    exact hh.symm

theorem Known.read_all [CharP (ResidueField A) p] (h : Known A σ l) (g : Holds σ db)
    (he : r.all (fun t => fits p l db t.1 t.2) = true) : Known A σ r :=
  fun x y hy => h.read g (p := p) (List.all_eq_true.mp he (x,y) hy)

end J2.Check
