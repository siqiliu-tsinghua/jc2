module

public import J2.OuterFour.Ratio

/-! # The first three diagonals at a fourfold centre -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open Variation

variable {K : Type*} [Field K] {f u v h : K[X]} {z J r a b c d k w p e t l : K}

def top (z : K) (f : K[X]) (i : ℕ) := read z f 0 0 0 0 i
def low (z : K) (f u : K[X]) := (atRoot z (row f u 0 0 1)).coeff 8
def lin (z : K) (f u : K[X]) (i : ℕ) := read z f u 0 0 1 i
def quad (z : K) (f u v : K[X]) (i : ℕ) := read z f u v 0 2 i

/-- Reading a diagonal only depends on its row polynomial. -/
private theorem read_congr {u' v' h' : K[X]} {j : ℕ}
    (he : row f u v h j = row f u' v' h' j) :
    read z f u v h j = read z f u' v' h' j := by
  funext i
  rw [read,read,he]

theorem top_read (z : K) (f u v h : K[X]) : top z f = read z f u v h 0 :=
  read_congr (u := 0) (v := 0) (h := 0) (j := 0) (by rw [row,row])

theorem lin_read (z : K) (f u v h : K[X]) : lin z f u = read z f u v h 1 :=
  read_congr (v := 0) (h := 0) (j := 1) (by rw [row,row])

theorem quad_read (z : K) (f u v h : K[X]) : quad z f u v = read z f u v h 2 :=
  read_congr (h := 0) (j := 2) (by rw [row,row])

structure Base (S : ℕ → K) (r a c : K) : Prop where
  one : S 1 = r*144*S 0
  two : 2*S 2 = r*159*S 1+a*126*S 0
  three : 3*S 3 = r*174*S 2+a*141*S 1+c*108*S 0

structure First (S T : ℕ → K) (r a b c d k : K) : Prop where
  zero : T 0 = 3*S 0*k
  one : T 1 = r*105*T 0
  two : 2*T 2 = r*120*T 1+a*90*T 0+b*12*S 0
  three : 3*T 3 = r*135*T 2+a*105*T 1+b*13*S 1+c*75*T 0+d*126*S 0

structure Second (S T U : ℕ → K) (r a b c d k w : K) : Prop where
  zero : U 0 = 3*S 0*k^2*(1+w)
  one : U 1 = r*66*U 0
  two : 2*U 2 = r*81*U 1+a*54*U 0+b*9*T 0
  three : 3*U 3 = r*96*U 2+a*69*U 1+b*10*T 1+c*42*U 0+d*93*T 0

structure Contacts (z : K) (f u v : K[X]) (r a b c d k w : K) : Prop where
  base : Base (top z f) r a c
  small : low z f u = 0
  first : First (top z f) (lin z f u) r a b c d k
  second : Second (top z f) (lin z f u) (quad z f u v) r a b c d k w
  angle : quartic w = 0

theorem Test.of_initial [CharZero K] {d' : K} (h₁ : Test f u v h z J k)
    (hi : Initial (read z f u v h) (Variation.leading z (expand K 2 f)) J p e d' t l)
    (hl : l*p = k) (hc : Chain (read z f u v h) r a b c d) :
    Contacts z f u v r a b c d k (ratio p e) := by
  have hlow := h₁.low 1 (by decide) 8 (by decide)
  rw [row] at hlow
  refine ⟨?_,by rw [OuterFour.low,row]; exact hlow,?_,?_,ratio_eq hi.data⟩
  · rw [top_read z f u v h]
    constructor
    · have := hc.one 0 (by decide); norm_num [baseDegree,above] at this; exact this
    · have := hc.two 0 (by decide); norm_num [baseDegree,above] at this; exact this
    have := hc.three 0 (by decide); norm_num [baseDegree,above] at this; exact this
  · rw [top_read z f u v h,lin_read z f u v h]
    constructor
    · rw [hi.one,hi.zero,← hl]; ring
    · have := hc.one 1 (by decide); norm_num [baseDegree,above] at this; exact this
    · have := hc.two 1 (by decide); norm_num [baseDegree,above] at this; exact this
    have := hc.three 1 (by decide); norm_num [baseDegree,above] at this; exact this
  rw [top_read z f u v h,lin_read z f u v h,quad_read z f u v h]
  refine ⟨initial_second hi hl,?_,?_,?_⟩
  · have := hc.one 2 (by decide); norm_num [baseDegree,above] at this; exact this
  · have := hc.two 2 (by decide); norm_num [baseDegree,above] at this; exact this
  have := hc.three 2 (by decide); norm_num [baseDegree,above] at this; exact this

theorem Test.contacts [CharZero K] (h₁ : Test f u v h z J k) :
    ∃ r a b c d w, Contacts z f u v r a b c d k w := by
  obtain ⟨p,e,d',t,l,hi,hl⟩ := h₁.angle.first
  obtain ⟨r,a,b,c,d,hc⟩ := h₁.angle.rows
  exact ⟨_,_,_,_,_,_,h₁.of_initial hi hl hc⟩

end J2.OuterFour
