module

public import J2.ThreeNinetyOne.Eleven.ShortFifth

/-! # Transfer the fifth mean once the last inner entry vanishes -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

variable {y : ℕ → ResidueField O} {T : ResidueField O}

theorem Edge.Bound.early [CharP (ResidueField O) 7] (b : Edge.Bound O r d x)
    (hs : Split O f r t) (hl : l.coeff 0 = 1) (he : Agree 55 (l^4) r)
    (hj : 0 < i) (hi : i < 7) : Red O (d*l.coeff i) (x i) := by
  have hh := Edge.root hs b hl he i (by omega)
  have hz : ∀ i : Fin 7, 0 < i.val →
      Edge.zero (Edge.seed i - Edge.measure (fun j => (j,1)) i) := by decide +kernel
  simpa [Edge.value] using Edge.read (b:=b) (i:=i) (p:=fun j => (j,1)) hs hh (hz ⟨i,hi⟩ hj) hi

theorem gap_bound (hx : Parallel O d (a,b) (c,e)) (he : e = 0) (hc : Red O (d*c) A) :
    Red O (d*(a-b)) A := by
  obtain ⟨_,_,_,_,_,_,hu,hv⟩ := hx
  dsimp at hu hv
  rw [he,sub_zero] at hv
  rwa [hv.eq hc rfl] at hu

variable [CharZero K] [CharP (ResidueField O) 7]
  (st : Stage O f g h r t l w v z c e δ P Q H D)
  (sc : Zoom O δ v z ε B V Z)
include st sc

variable (s : Fifth O r c ε x y)
include s

omit sc [CharZero K] in
theorem Fifth.residual (hj : 0 < i) (hi : i < 7) : Red O (ε^5*(h.coeff i-w.coeff i)) (x i) := by
  have ht := st.roots
  have hu := ht.aligned s.first st.frame st.split i (by omega)
  have hw := outer_unit st.frame ht.large ht.w0
  rw [Parallel.join,Parallel.join,(Echo.root hw).first _ hi] at hu
  exact gap_bound hu (by simp [shell_coeff,slot,show i ≠ 0 by omega,show i ≠ 7 by omega,
    show i ≠ 14 by omega]) (s.first.early st.split ht.l0 ht.left hj hi)

omit [CharZero K] in
theorem Fifth.graded (hx : ∀ i < 7, x i = 0) :
    Graded O ε 6 h.coeff (Good.dilate B H).coeff := by
  have ht := Graded.root (n:=6) (sc.root st.frame.nz st.roots.large)
  intro i hi
  by_cases hz : i = 0
  · subst i
    simpa only [st.source.sys.one,st.roots.w0] using ht 0 hi
  have he := s.residual st (by omega : 0 < i) (by omega)
  rw [hx _ (by omega)] at he
  have hn := he.mul (sc.small.pow (5-i))
  rw [zero_mul] at hn
  have hu : Red O (ε^i*(h.coeff i-w.coeff i)) 0 := by
    convert hn using 1
    have hl := sc.nz
    rw [inv_pow,show ε^5=ε^i*ε^(5-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    field_simp
  simpa [Weight,← mul_add] using hu.add (ht _ hi).red

theorem Fifth.mean (hl : low2 (Good.dilate B H).coeff 1 V Z 5 = 0) :
    meanSlot (Good.dilate B H).coeff 1 V Z = 0 := by
  have hv : Weight O ε 1 v V := by simpa [Weight] using sc.vel
  have hh := s.graded st sc (s.terminal st sc hl).1
  apply (hh.mean hv sc.gap).red.eq (Red.zero O)
  rw [st.source.sys.mean,mul_zero]

end Short

end J2.ThreeNinetyOne.Eleven
