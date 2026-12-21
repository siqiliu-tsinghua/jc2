module

public import J2.ThreeNinetyOne.Eleven.SingleMean

/-! # Leading terms of the third response after dividing by the common scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent

theorem move_factor {x y : ℕ → K} (hx : ∀ i, y i = c*x i) (i k : ℕ) (a b d : K) :
    move k (d*a) (d*b) y i = d*c*move k a b x i := by
  simp only [move,back,hx]
  split <;> ring

theorem force_factor (x : ℕ → K) (i : ℕ) (a b z d : K) :
    force3 x (d*a) (d*b) z i = d*(force3 x a b z i+(d^2-1)*force3 x a b 0 i) := by
  have h1 (j : ℕ) := move_factor (x:=x) (y:=x) (c:=1) (fun k => (one_mul _).symm)
    j 1 a b d
  have h2 (j : ℕ) := move_factor h1 j 0 a b d
  have h3 (j : ℕ) := move_factor h2 j 0 a b d
  simp only [force3,h3,h2]
  have hx : back 1 (move 0 (d*a) (d*b) (move 1 (d*a) (d*b) x)) i =
      d*(d*1)*back 1 (move 0 a b (move 1 a b x)) i := by
    simp only [back,h2]
    split <;> ring
  rw [hx]
  ring

theorem peel_factor {x y w : ℕ → K} (h : ℕ → K) (j : ℕ)
    (he : ∀ i, w i = d*(x i+(d^2-1)*y i)) (i : ℕ) :
    peel h 6 31 j w i = d*(peel h 6 31 j x i+(d^2-1)*peel h 6 31 j y i) := by
  simp only [peel,he]
  ring

def divided (x : ℕ → K) (a b z d : K) (i : ℕ) :=
  low3 x a b z i+(d^2-1)*low3 x a b 0 i

theorem divided_eq (x : ℕ → K) (a b z d : K) (i : ℕ) :
    low3 x (d*a) (d*b) z i = d*divided x a b z d i :=
  peel_factor x 2 (peel_factor x 1 (peel_factor x 0
    (fun i => force_factor x i a b z d))) i

theorem cross (x : Lifted O f g h u v z F G H U V Z)
    (hd : d ≠ 0) (hu : u = d*a) (hv : v = d*b) :
    divided h.coeff a b z d 4*high3 h.coeff 0 -
      divided h.coeff a b z d 3*high3 h.coeff 1 = 0 := by
  obtain ⟨r,s,j,hj,hj'⟩ := x.third
  have h₀ := third_rows x.unit hj (by decide : 0 < 9)
  have h₁ := third_rows x.unit hj (by decide : 1 < 9)
  rw [hu,hv,divided_eq] at h₀ h₁
  apply mul_left_cancel₀ (mul_ne_zero hj' hd)
  linear_combination high3 h.coeff 0*h₁ - high3 h.coeff 1*h₀

structure Head (x : ℕ → K) : Prop where
  h₀ : x 0 = 1
  h₁ : x 1 = 1
  h₂ : x 2 = 0
  h₃ : x 3 = 0
  h₄ : x 4 = 0
  h₅ : x 5 = 0

variable [CharP K 7] {y : ℕ → K}

theorem Head.third (hy : Head y) (a b z : K) : low3 y a b z 4 = b*z := by
  have hp : (7:K) = 0 := CharP.cast_eq_zero K 7
  norm_num [low3,peel,force3,move,back,hy.h₀,hy.h₁,hy.h₂,hy.h₃,hy.h₄]
  linear_combination (-905084928*b^3 + 2693705*b*z)*hp

theorem Head.second (hy : Head y) (a b z : K) : low2 y a b z 3 = z-3*b^2 := by
  have hp : (7:K) = 0 := CharP.cast_eq_zero K 7
  norm_num [low2,peel,force2,move,back,hy.h₀,hy.h₁,hy.h₂,hy.h₃]
  linear_combination (-231387*b^2-1607*z)*hp

theorem Head.lim (hy : Head y) (a b z d : K) : divided y a b z d 4 = b*z := by
  simp [divided,hy.third]

omit [CharP K 7] in
theorem red_divided {Y : ℕ → ResidueField O} (hy : Match (Red O) 49 h.coeff Y)
    (ha : Red O a A) (hb : Red O b B) (hz : Red O z Z) (hd : Red O d D) :
    Match (Red O) 49 (divided h.coeff a b z d) (divided Y A B Z D) := by
  intro j hj
  have T := residue_rules O
  exact (T.third (by decide) hy ha hb hz j hj).add (((hd.pow 2).sub (Red.one O)).mul
    (T.third (by decide) hy ha hb (Red.zero O) j hj))

omit [CharP K 7] in
theorem leading [CharP (ResidueField O) 7] {Y : ℕ → ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z)
    (hy : Match (Red O) 49 h.coeff Y) (hY : Head Y)
    (hs : high3 Y 0 ≠ 0) (ht : high3 Y 1 = 0)
    (hd : d ≠ 0) (hr : Red O d D) (ha : Red O a A) (hb : Red O b B)
    (hu : u = d*a) (hv : v = d*b) : B*Z = 0 := by
  have he := red_divided hy ha hb x.rz hr
  have hh := (residue_rules O).far3 hy
  have hx := ((he 4 (by decide)).mul (hh 0 (by decide))).sub
    ((he 3 (by decide)).mul (hh 1 (by decide)))
  have hl := hx.of_eq_zero (cross x hd hu hv)
  rw [ht,mul_zero,sub_zero,hY.lim] at hl
  exact (mul_eq_zero.mp hl).resolve_right hs

section

variable [CharP (ResidueField O) 7] [IsAlgClosed K] {Y : ℕ → ResidueField O}

omit [CharP K 7] in
theorem active (x : Lifted O f g h u v z F G H U V Z)
    (hy : Match (Red O) 49 h.coeff Y) (hY : Head Y)
    (hs : high3 Y 0 ≠ 0) (ht : high3 Y 1 = 0) :
    (U ≠ 0 ∨ V ≠ 0) ∧ V*Z = 0 := by
  refine ⟨?_,leading x hy hY hs ht one_ne_zero (Red.one O) x.ru x.rv
    (one_mul _).symm (one_mul _).symm⟩
  by_contra! hx
  obtain ⟨hu,hv⟩ := hx
  subst U V
  have hn := x.active.resolve_left (not_not.mpr rfl)
  have hz := hn.resolve_left (not_not.mpr rfl)
  let w : Fin 2 → K := ![u,v]
  obtain ⟨d,hd,hm,i,hi⟩ := weighted O w (fun _ => 1) (fun _ => Nat.one_pos) ⟨0,x.nonzero⟩
  simp only [pow_one] at hm hi
  let r (j : Fin 2) : O := ⟨w j*d,hm j⟩
  have hr (j : Fin 2) : Red O (d*w j) (residue O (r j)) := ⟨_,mul_comm _ _,rfl⟩
  have hi' : residue O (r i) ≠ 0 := by
    rw [show r i = 1 from Subtype.ext hi,map_one]
    exact one_ne_zero
  let A := residue O (r 0)
  let B := residue O (r 1)
  have ha : Red O (d*u) A := hr 0
  have hb : Red O (d*v) B := hr 1
  have hs' : Red O d⁻¹ 0 := by
    have hz' : Red O (w i) 0 := by
      fin_cases i
      · exact x.ru
      exact x.rv
    rwa [eq_inv_of_mul_eq_one_left hi] at hz'
  have hv' := leading x hy hY hs ht (inv_ne_zero hd) hs' ha hb
    (inv_mul_cancel_left₀ hd _).symm (inv_mul_cancel_left₀ hd _).symm
  have hb' := (mul_eq_zero.mp hv').resolve_right hz
  have ha' : A ≠ 0 := by
    fin_cases i
    · exact hi'
    exact (hi' hb').elim
  have hg := guard x (inv_ne_zero hd) hs' ha hb
    (inv_mul_cancel_left₀ hd _).symm (inv_mul_cancel_left₀ hd _).symm
  have hh := (x.root.coeff 1).eq (hy 1 (by decide)) rfl
  have hp : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  rw [hb',hh,hY.h₁,show (43:ResidueField O) = 1 by linear_combination 6*hp,
    show (8:ResidueField O) = 1 by linear_combination hp,
    show (6:ResidueField O) = -1 by linear_combination hp] at hg
  simp [ha',hz] at hg

end

end Single

end J2.ThreeNinetyOne.Eleven
