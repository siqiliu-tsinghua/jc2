module

public import J2.ThreeNinetyOne.Eleven.ShortCommon

/-! # Three repeated entries of the inner response vanish -/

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

open Edge

namespace Common

def diff (x y : ℕ → K) (i : ℕ) := value y y₂ i - value x a₂ i

section
variable [CharZero K] [CharP (ResidueField O) 7]
  (hx : Edge.Bound O r d x) (hy : Edge.Bound O r (d*c) y) (st : Stage O f g h r t l w v z c e δ P Q H D)
  (hs : Red O (d*7) 0)
include hx hy st hs

theorem pure_of_seven (hi : i < 10) :
    Red O (d*(6*low2 (shell K*w).coeff 1 v z (2+i))) (diff x y i) := by
  have ht := st.roots
  have hu := sub_eq_zero.mp (st.source.sys.two i hi)
  rw [div_eq_iff (by norm_num : (37:K)*38 ≠ 0)] at hu
  have hd := ht.high hy st.frame st.split st.nz hi
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have hn := (Red.ofNat O 6).mul ((Red.ofNat O 37).mul (Red.ofNat O 38))
  rw [show (6:ResidueField O)*(37*38)=1 by linear_combination 1205*h₇] at hn
  have hy : Red O (d*(6*low2 h.coeff 1 v z (2+i))) (value y y₂ i) := by
    rw [hu]
    simpa only [one_mul,← mul_assoc,mul_comm,mul_left_comm] using hn.mul hd
  exact ((ht.aligned hx st.frame st.split).low_2 st.vel st.gap (by omega : 2+i < 49)).extract
    (Red.ofNat O 6) hy ((Edge.rows st.split hx ht.l0 ht.left).low₂ i hi)
    (Echo.shell2 hs (by omega))

theorem recurrence_of_seven (hi : i < 10) :
    Red O (d*(6*(low2 w.coeff 1 v z (2+i) + 2*back 7 (low2 w.coeff 1 v z) (2+i))))
      (diff x y i) := by
  have hw := outer_unit st.frame st.roots.large st.roots.w0
  have hr := ((Echo.root hw).second st.vel.mem st.gap.mem).reduce
    hs (by omega : 2+i < 14)
  have hx := (pure_of_seven hx hy st hs hi).sub ((Red.ofNat O 6).mul hr)
  rw [mul_zero,sub_zero] at hx
  convert hx using 1
  ring

end

variable [CharZero K] [CharP (ResidueField O) 7]
  (s : Common O r c ε d x y T) (st : Stage O f g h r t l w v z c e δ P Q H D)
  (sc : Zoom O δ v z ε B V Z)
include s st sc

theorem pure (hi : i < 10) :
    Red O (d*(6*low2 (shell K*w).coeff 1 v z (2+i))) (diff x y i) :=
  pure_of_seven s.first s.second st (s.seven st.frame sc) hi

theorem recurrence (hi : i < 10) :
    Red O (d*(6*(low2 w.coeff 1 v z (2+i) + 2*back 7 (low2 w.coeff 1 v z) (2+i))))
      (diff x y i) :=
  recurrence_of_seven s.first s.second st (s.seven st.frame sc) hi

theorem entry (hi : i < 5) :
    Red O (d*(6*low2 w.coeff 1 v z (2+i))) (diff x y i) := by
  simpa [back,show ¬7 ≤ 2+i by omega] using s.recurrence st sc (by omega : i < 10)

omit [CharZero K] [CharP (ResidueField O) 7] in
theorem tail (hi : 5 < i) (hk : i < 12) :
    Red O (d*(6*low2 w.coeff 1 v z i)) 0 := by
  have hh := Graded.root (n:=12) (sc.root st.frame.nz st.roots.large)
  have hv : Weight O ε 1 v V := by simpa [Weight] using sc.vel
  have he := s.rest sc hi (hh.second (by decide) hv sc.gap i hk)
  rw [mul_left_comm d]
  simpa using (Red.ofNat O 6).mul he

theorem repeat_eq (hi : i < 3) : diff x y i = 0 := by
  have hr := s.recurrence st sc (by omega : i+7 < 10)
  rw [back,ite_eq_left (by omega : 7 ≤ 2+(i+7)),show 2+(i+7)-7=2+i by omega] at hr
  have he := (s.tail st sc (by omega : 5 < 2+(i+7)) (by omega)).add
    ((Red.ofNat O 2).mul (s.entry st sc (by omega : i < 5)))
  have hm := hr.eq he (by ring)
  rw [zero_add,show diff x y (i+7) = diff x y i by interval_cases i <;> rfl] at hm
  linear_combination -hm

theorem middle (hj : 4 ≤ i) (hi : i < 7) : diff x y i = 0 := by
  have h₀ : back 7 (low2 w.coeff 1 v z) (2+i) = 0 := by
    interval_cases i <;> norm_num [back,low2,peel,force2,move,st.roots.w0]
    ring
  have hr := s.recurrence st sc (by omega : i < 10)
  rw [h₀,mul_zero,add_zero] at hr
  exact hr.eq (s.tail st sc (by omega) (by omega)) rfl

theorem fifth_eq :
    diff x y 3 = T*(6*low2 (Good.dilate B H).coeff 1 V Z 5) := by
  have hh := Graded.root (n:=6) (sc.root st.frame.nz st.roots.large)
  have hv : Weight O ε 1 v V := by simpa [Weight] using sc.vel
  have hx := (Weight.plain (Red.ofNat O 6)).mul (hh.second (by decide) hv sc.gap 5 (by decide))
  exact (s.entry st sc (by decide : 3 < 5)).eq (s.little sc.nz hx.red) rfl

end Common

end Short

end J2.ThreeNinetyOne.Eleven
