module

public import J2.Check.Lanes.Power
public import J2.Check.Horner

/-! # Bézout identities over prime fields with byte-sized coefficients -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

variable {K : Type*} [Field K] {x y u v : K} {p : ℕ} {c : Cell} {σ : ℕ → K}
    {fs : List Expr} {cs : List Codes}

/-- Evaluate integer coefficients and an integral multiplier modulo p
before packing the resulting polynomial in the specified coordinate. -/
def substitute (p : ℕ) (c : Cell) (k : ℤ) : List ℤ → Cell
  | [] => .lit 0
  | a::l => (Cell.lit ((k*a)%(p:ℤ)).toNat).plus (c.prod (substitute p c k l))

def combination : List Expr → List Codes → Expr
  | f::fs, l::ls => merge (mul f (loadBase 256 l)) (combination fs ls)
  | _, _ => []

def bezout (p : ℕ) (fs : List Expr) (cs : List Codes) : Bool :=
  vanish p (merge [(1,.lit 1)] (combination fs cs))

theorem substitute_ok [CharP K p] (h : c.Encodes x y u) (hp : 0 < p) (k : ℤ) (l : List ℤ) :
    (substitute p c k l).Encodes x y (k*Horner.val u l) := by
  induction l with
  | nil => simpa [substitute,Horner.val] using Cell.lit_ok x y 0
  | cons a l ih =>
    have hh := (Cell.lit_ok x y ((k*a)%(p:ℤ)).toNat).add (h.mul ih)
    rw [Packed.char_cast hp,Int.cast_mul] at hh
    rw [substitute,Horner.val,mul_add,mul_left_comm (k:K) u]
    exact hh

theorem quotient_ok [CharP K p] (h : c.Encodes x y u) (hp : 0 < p) (d k : ℕ)
    (hi : (d:ZMod p)*k = 1) (l : List ℤ) :
    (substitute p c k l).Encodes x y (Horner.val u l/d) := by
  have hh := congrArg (ZMod.castHom (dvd_refl p) K) hi
  rw [map_mul,map_natCast,map_natCast,map_one] at hh
  have he := substitute_ok h hp k l
  rw [Int.cast_natCast,← inv_eq_of_mul_eq_one_right hh,mul_comm,← div_eq_mul_inv] at he
  exact he

theorem combination_ok (h : ∀ f ∈ fs, Means σ x y f 0) (cs : List Codes) :
    Means σ x y (combination fs cs) 0 := by
  induction fs generalizing cs with
  | nil => exact .nil
  | cons f fs ih =>
    cases cs with
    | nil => exact .nil
    | cons l ls =>
      obtain ⟨v,hv⟩ := load_base_ok σ x y 256 l
      have ht := ((h f List.mem_cons_self).prod hv).add
        (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) ls)
      rw [zero_mul,zero_add] at ht
      exact ht

theorem bezout_false [CharP K p] (hp : p ≤ 256) (h : ∀ f ∈ fs, Means σ x y f 0)
    (he : bezout p fs cs = true) : False := by
  have h₁ : Means σ x y [(1,.lit 1)] 1 :=
    Means.atom (by simpa using Cell.lit_ok x y 1)
  have hz := (h₁.add (combination_ok h cs)).zero_byte hp he
  rw [add_zero] at hz
  exact one_ne_zero hz

end J2.Check.Lanes
