module

public import J2.Twelve375.Spectrum

/-! # The starting rows of the finite elimination -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

open Check

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d q r : K} {σ : ℕ → K}

def outerAngle : Check.Sum :=
  [(1,1),(tag 3 4 0,-9),(tag 3 4 0*tag 3 4 0,27)]

def innerAngle : Check.Sum :=
  [(label 9,1),(label 9*label 9,-9),(label 9*label 9*label 9,27)]

def amplitude : Check.Sum :=
  [(label 10^5,7),(tag 3 4 0*label 9*label 9,20250),(tag 3 4 0*label 9,-3375),
   (tag 3 4 0,75),(label 9*label 9,-2700),(label 9,450),(1,-10)]

def seed : Book :=
  [(label 0,1,[(1,1)]),(label 1,1,[]),(label 7,243,[(1,-50),(tag 3 4 0,375)]),
   (tag 3 0 6,1,[(1,1)]),(tag 3 2 3,1,[(1,1)]),
   (tag 5 0 10,1,[(1,1)]),(tag 5 2 7,3,[(1,5)]),
   (tag 5 4 4,9,[(1,5),(tag 3 4 0,15)]),(tag 5 6 1,81,[(1,-5),(tag 3 4 0,90)]),
   (tag 3 1 5,1,[]),(tag 5 6 6,1,[]),
   (tag 3 2 5,1,[(label 2,-3),(label 10,-1)]),
   (tag 3 4 4,1,[(label 2*label 2,3),(label 2*label 10,2),(label 9*label 10*label 10,1)]),
   (tag 3 6 3,1,[(label 2*label 2*label 2,-1),(label 2*label 2*label 10,-1),
      (label 2*label 9*label 10*label 10,-1)])]

def middle : Book := [(tag 3 2 4,11,[(1,-25)]),(tag 5 2 8,33,[(1,-125)])]

def firstJet : Book := [(label 2,99,[(1,29),(label 10,-55),(label 8*label 8,330)])]

structure Start (σ : ℕ → K) : Prop where
  rows : Rows σ
  known : Holds σ seed
  outer : Check.eval σ outerAngle = 0
  inner : Check.eval σ innerAngle = 0
  scale : Check.eval σ amplitude = 0
  one : value σ (tag 3 2 3) = 1
  jet : Holds σ middle → Holds σ firstJet

variable [CharZero K]

theorem Tidy.seed (h : Tidy P Q t d J)
    (h25 : entry P 2 5 = -r-3*t.a)
    (h44 : entry P 4 4 = q*r^2+2*t.a*r+3*t.a^2)
    (h63 : entry P 6 3 = -(t.a^3+r*t.a^2+q*r^2*t.a)) :
    Holds (assign P Q t J d q r) seed := by
  obtain ⟨h27,hq4,h61,_,hJ⟩ := h.outer
  have hP : entry P 0 6 = 1 := h.left.lead
  have hQ : entry Q 0 10 = 1 := h.right.lead
  simp (disch := decide) only [Holds,Twelve375.seed,List.forall_mem_cons,List.not_mem_nil,
    forall_const,IsEmpty.forall_iff,eval_form,Check.eval,value_mul,value_one,read_P,read_Q,
    read_head,atSlot,Jet.coef,hP,hQ,h.main,h.first,h.sixth,h25,h44,h63,h27,hq4,h61]
  norm_num
  refine ⟨by linear_combination -hJ,?_⟩
  repeat' constructor
  all_goals ring

theorem Tidy.firstJet (h : Tidy P Q t d J) (h25 : entry P 2 5 = -r-3*t.a)
    (hv : Holds (assign P Q t J d q r) middle) :
    Holds (assign P Q t J d q r) firstJet := by
  have h₂ := hv (tag 3 2 4,11,[(1,-25)]) (by unfold middle; exact List.mem_cons_self)
  have h₃ := hv (tag 5 2 8,33,[(1,-125)]) (by unfold middle; exact List.mem_cons.mpr (.inr
    List.mem_cons_self))
  simp (disch := decide) only [eval_form,Check.eval,value_one,read_P,read_Q] at h₂ h₃
  norm_num at h₂ h₃
  have ht := h.spectrum h25 (by linear_combination -h₂/11) (by linear_combination -h₃/33)
  refine (Check.start _).cons ?_
  simp (disch := decide) only [eval_form,Check.eval,value_mul,value_one,read_head,atSlot,Jet.coef]
  norm_num
  linear_combination -11*ht/12

theorem Tidy.start (h : Tidy P Q t d J) : ∃ σ : ℕ → K, Start σ := by
  obtain ⟨q,r,h25,h44,h63,hy,hj⟩ := h.inner
  obtain ⟨_,_,_,ha,hJ⟩ := h.outer
  refine ⟨_,h.rows q r,h.seed h25 h44 h63,?_,?_,?_,?_,h.firstJet h25⟩
  · simp (disch := decide) only [outerAngle,Check.eval,value_mul,value_one,read_P]
    norm_num
    linear_combination ha
  · simp (disch := decide) only [innerAngle,Check.eval,value_mul,read_head,atSlot]
    norm_num
    linear_combination hy
  · simp (disch := decide) only [amplitude,Check.eval,value_mul,value_pow,value_one,
      read_head,read_P,atSlot]
    norm_num
    linear_combination (270*q^2-45*q+1)*(hj-hJ)/5 - (1350*q-375)*r^5*hy
  rw [read_P (by decide),h.main]

abbrev Slice := ℕ × ℕ × ℕ × ℕ

def readRows (db aux : Book) (rs : List Slice) : List Check.Sum :=
  outerAngle :: rs.map fun ⟨i,j,d,e⟩ => substitute aux 4 e (substitute db 10 d (equation i j))

omit [CharZero K] in
theorem Start.read {db aux : Book} (h : Start σ) (hd : Holds σ db)
    (ha : Holds σ aux) (rs : List Slice) : Zeroes σ (readRows db aux rs) := by
  apply Zeroes.cons _ h.outer
  intro f hf
  obtain ⟨⟨i,j,m,n⟩,_,rfl⟩ := List.mem_map.mp hf
  rw [ha.substitute,hd.substitute,h.rows i j,mul_zero,mul_zero]

end J2.Twelve375
