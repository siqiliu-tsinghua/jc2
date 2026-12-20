module

public import J2.Sixfold392.Mark

/-! # Offsets for the terms containing derivatives of the quadratic -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

abbrev Paint (K : Type*) := List (Cell × K)

def paint (V : Plane K) (L : Paint K) := (L.map fun p => C p.2*atom V p.1).sum

def ink (a b c d t A B : K) (o : ℕ) : Paint K :=
  if o = 0 then
    [(⟨0,0,true⟩,2*A),(⟨0,0,false⟩,-a*A),(⟨1,0,false⟩,-b*A),(⟨2,0,false⟩,-c*A)]
  else if o = 1 then
    [(⟨0,1,false⟩,2*A),(⟨0,0,true⟩,a*A),(⟨1,0,true⟩,b*(A+B)),
     (⟨2,0,true⟩,c*(A+2*B)),(⟨3,0,false⟩,a*d*(2*A+3*B)),(⟨4,0,false⟩,-t*(2*A+4*B))]
  else
    [(⟨0,1,true⟩,2*A),(⟨0,0,true⟩,a^2*A),(⟨1,0,true⟩,a*b*(2*A+B)),
     (⟨2,0,true⟩,(b^2+2*a*c)*(A+B)),(⟨3,0,true⟩,(b*c+a*d)*(2*A+3*B)),
     (⟨4,0,true⟩,(c^2-2*t)*(A+2*B)),(⟨0,1,false⟩,a*A),(⟨1,1,false⟩,b*(A+B)),
     (⟨2,1,false⟩,c*(A+2*B)),(⟨3,0,false⟩,a^2*d*A),
     (⟨4,0,false⟩,a*d*b*(A+B)-a*t*A),(⟨5,0,false⟩,a*d*c*(A+2*B)-t*b*(A+B)),
     (⟨6,0,false⟩,-t*c*(A+2*B))]

theorem quad_der :
    pderiv 1 (quad a b c d t) = 2*y K-phi a b c ∧
    hor (quad a b c d t) = (C b*x K+2*C c*x K^2)*y K+
      3*C a*C d*x K^3-4*C t*x K^4 := by
  constructor <;> simp [quad,phi,hor,y,x]
  ring

set_option maxHeartbeats 600000 in
theorem ink_eq {A B : ℤ} {o : ℕ} (ho : o ≤ 2) (hb : o = 0 → B = 0) :
    paint (quad a b c d t) (ink a b c d t A B o) =
      A*y K^o*pderiv 1 (quad a b c d t)+B*y K^(o-1)*hor (quad a b c d t) := by
  rw [quad_der.1,quad_der.2]
  interval_cases o <;>
    norm_num [paint,ink,atom,quad,phi,map_ofNat] at hb ⊢
  all_goals try rw [hb]
  all_goals ring


def Cell.offset (s : Cell) (i j : ℕ) : Cell := ⟨i+s.i,j+s.j,s.odd⟩

def pick (s : Cell) (i j : ℕ) : Paint K → K
  | [] => 0
  | (r,z)::L => if r.offset i j = s then z+pick s i j L else pick s i j L

theorem Tap.pick_eq {s : Cell} {F : Plane K →ₗ[K] K} (h : Tap V s F) (i j : ℕ)
    (L : Paint K) :
    F (x K^i*V^j*paint V L) = pick s i j L := by
  induction L with
  | nil => simp [paint,pick]
  | cons p L ih =>
    obtain ⟨r,z⟩ := p
    rw [show paint V ((r,z)::L) = C z*atom V r + paint V L by simp [paint],
      mul_add,map_add,ih,show x K^i*V^j*(C z*atom V r) = C z*atom V (r.offset i j) by
        obtain ⟨k,l,(_|_)⟩ := r <;> simp [atom,Cell.offset,pow_add] <;> ring,scaleF,h,pick]
    split <;> simp_all

def Mark.read (a b c d t : K) (s : Cell) (m : Mark) :=
  (if (⟨m.pos.i,m.pos.j,m.pos.o == 2⟩ : Cell) = s then (m.D:K) else 0) +
    pick s m.pos.i (m.pos.j-1) (ink a b c d t m.A m.B m.pos.o)

def Mark.Ok (m : Mark) : Prop := m.pos.o ≤ 2 ∧ (m.pos.o = 0 → m.B = 0)

theorem Tap.read {s : Cell} {F : Plane K →ₗ[K] K} (h : Tap (quad a b c d t) s F)
    {m : Mark} (hm : m.Ok) :
    F (m.out (quad a b c d t)) = m.read a b c d t s := by
  let V := quad a b c d t
  have hu : x K^m.pos.i*((m.D:Plane K)*V^m.pos.j*y K^(m.pos.o-1)) =
      C (m.D:K)*atom V ⟨m.pos.i,m.pos.j,m.pos.o == 2⟩ := by
    have hl := hm.1
    generalize m.pos.o = o at hl ⊢
    interval_cases o <;> norm_num [atom] <;> ring
  rw [Mark.out,mul_add,map_add,hu,scaleF,h,← ink_eq hm.1 hm.2,← mul_assoc,h.pick_eq,Mark.read]
  split <;> simp

theorem mark_ok {s u : Bin} (E F : ℤ) (ho : s.o+u.o ≤ 2) : (mark E F s u).Ok := by
  refine ⟨ho,?_⟩
  simp [mark,Bin.join]
  aesop

end J2.Sixfold392
