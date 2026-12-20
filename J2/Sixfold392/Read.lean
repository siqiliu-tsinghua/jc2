module

public import J2.Sixfold392.Filter

/-! # The source up to the first nonzero layer -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

open Sixfold.Last

def excess (a b c d t A B m n : K) : Paint K :=
  [(⟨10,0,false⟩,1),(⟨9,0,false⟩,B),(⟨0,0,true⟩,A*b),(⟨1,0,true⟩,A*c),
   (⟨2,0,false⟩,A*a*d),(⟨3,0,false⟩,-A*t),
   (⟨2,0,true⟩,2*A*d),(⟨3,0,true⟩,2*A*n),(⟨4,0,true⟩,-2*A*m),
   (⟨5,0,false⟩,A*d^2),(⟨6,0,false⟩,2*A*d*n),(⟨7,0,false⟩,A*(n^2-2*m*d)),
   (⟨8,0,false⟩,-2*A*n*m),(⟨9,0,false⟩,A*m^2)]

set_option maxHeartbeats 600000 in
theorem excess_eq (a b c d t A B m n : K) :
    x K^49+C B*x K^48+C A*(x K^38*drift m n d^2) =
      C A*atom (quad a b c d t) ⟨38,1,false⟩+C (A*a)*atom (quad a b c d t) ⟨38,0,true⟩+
      x K^39*(quad a b c d t)^0*paint (quad a b c d t) (excess a b c d t A B m n) := by
  norm_num [atom,quad,phi,drift,paint,excess,map_ofNat]
  ring

def Ask (s : Cell) : Prop := s.i ≤ 38 ∧ s ≠ ⟨38,1,false⟩
instance (s : Cell) : Decidable (Ask s) := by unfold Ask; infer_instance

theorem Tap.rhs {s : Cell} {F : Plane K →ₗ[K] K} (h : Tap (quad a b c d t) s F)
    (hs : Ask s) (L A B m n : K) :
    F (2*(C L*(x K^49+C B*x K^48+C A*(x K^38*drift m n d^2)))) =
      if s = ⟨38,0,true⟩ then 2*L*A*a else 0 := by
  have he : pick s 39 0 (excess a b c d t A B m n) = 0 := by
    generalize excess a b c d t A B m n = H
    induction H with
    | nil => rfl
    | cons p H ih =>
      obtain ⟨r,z⟩ := p
      rw [pick]
      split
      · next h' => subst s; have := hs.1; simp [Cell.offset] at this; omega
      · exact ih
  rw [two_mul,map_add,scaleF,excess_eq a b c d t,map_add,map_add,scaleF,scaleF,h,h,h.pick_eq,he]
  have hn := Ne.symm hs.2
  by_cases hh : s = ⟨38,0,true⟩
  · simp [hh]; ring
  · simp [hn,hh,Ne.symm hh]

structure Equations (a b c d t J : K) (p q : Cell → K) : Prop where
  an : a ≠ 0
  jn : J ≠ 0
  cell : ∀ s : Cell, Ask s → count a b c d t p q s allShots =
    if s = ⟨38,0,true⟩ then J else 0

theorem System.equations [CharZero K] (h : System R T a b c d t) :
    ∃ (J : K) (p q : Cell → K), Equations a b c d t J p q := by
  obtain ⟨p,hp⟩ := h.left.built (Or.inl rfl) h.an band_quad
    (quad_border (t := t)) h.rp
  obtain ⟨q,hq⟩ := h.right.built (Or.inr rfl) h.an band_quad
    (quad_border (t := t)) h.sp
  obtain ⟨L,A,B,m,n,hl,ha,he⟩ := h.source
  refine ⟨2*L*A*a,p,q,h.an,mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl)
    ha) h.an,?_⟩
  intro s hs
  obtain ⟨F,hF⟩ := tap (a := a) (b := b) (c := c) (d := d) (t := t) s
  rw [← hF.coupled hp hq,he,hF.rhs hs]


end J2.Sixfold392
