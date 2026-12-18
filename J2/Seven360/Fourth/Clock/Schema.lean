module

public import J2.Seven360.Fourth.Clock.Triangle

/-! # Packed bilinear products -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


abbrev E := Packed.Expr
abbrev Block := E × E

def openCodes (l : Codes) : E := l.map fun v => (v.1,wide 26 v.2)

def piece (c : ℤ) (x y : E) : E :=
  if c = 0 then [] else scale 1 (residue 5189 c) (Packed.mul x y)

def box (p : Vector) (a b : Block) : E :=
  merge (piece p.1 a.1 b.1)
    (merge (piece p.2.1 a.1 b.2) (merge (piece p.2.2.1 a.2 b.1) (piece p.2.2.2 a.2 b.2)))

def part (right : Bool) (a b : ℕ → Block) (p : Address) : E :=
  box (weights (factor p) p.1 right) (a p.2.1) (b p.2.2)

def feed (a b : ℕ → Block) (n : ℕ) : Block :=
  ((entries n).foldr (fun p s => merge (part false a b p) s) [],
   (entries n).foldr (fun p s => merge (part true a b p) s) [])

def Reveals (σ : ℕ → K) (e : Block) (x : K × K) :=
  Means σ 2 e.1 x.1 ∧ Means σ 2 e.2 x.2

def Reads (σ : ℕ → K) (a : ℕ → Block) (f : Layers K) :=
  ∀ n, Reveals σ (a n) (f n)

variable {σ : ℕ → K} {a b : ℕ → Block} {m g : Layers K}

theorem open_ok (σ : ℕ → K) (l : Codes) : ∃ u, Means σ 2 (openCodes l) u := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons e l ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨u,hu⟩ := wide_ok (value σ 2) 26 j
    obtain ⟨v,hv⟩ := ih
    exact ⟨_,u,v,hu,hv,rfl⟩

variable [CharP K 5189]

theorem piece_ok (c : ℤ) {x y : E} (hx : Means σ 2 x u) (hy : Means σ 2 y v) :
    Means σ 2 (piece c x y) ((c:K)*u*v) := by
  unfold piece
  split
  · rename_i h
    rw [h,Int.cast_zero,zero_mul,zero_mul]; rfl
  rw [mul_assoc]
  exact (hx.mul hy).scalar (residue_ok (by decide : 0 < 5189) _ _)

theorem box_ok (p : Vector) {x y : Block} {r s : K × K}
    (h : Reveals σ x r) (g : Reveals σ y s) :
    Means σ 2 (box p x y) (form p r s) := by
  simp only [form,add_assoc]
  exact (piece_ok _ h.1 g.1).merge
    ((piece_ok _ h.1 g.2).merge ((piece_ok _ h.2 g.1).merge (piece_ok _ h.2 g.2)))

theorem feed_ok (h : Reads σ a m) (k : Reads σ b g) (n : ℕ) :
    Reveals σ (feed a b n) (combine m g n) := by
  unfold feed combine
  induction entries n with
  | nil => exact ⟨rfl,rfl⟩
  | cons p l ih =>
    exact ⟨(box_ok _ (h _) (k _)).merge ih.1,(box_ok _ (h _) (k _)).merge ih.2⟩

end Clock

end Fourth

end J2.Seven360
