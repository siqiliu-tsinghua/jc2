module

public import J2.ThreeNinetyOne.Eleven.ThirteenRoot
public import J2.ThreeNinetyOne.Eleven.SepticJointReduction
public import J2.ThreeNinetyOne.Eleven.SingleThird

/-! # Retaining both responses when the two velocities have positive valuation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic

theorem choose (hu : Red O u U) (hv : Red O v V) (hn : u ≠ 0) :
    ∃ d p q D A B, d ≠ 0 ∧ u = d*p ∧ v = d*q ∧ Red O d D ∧ Red O p A ∧ Red O q B ∧
      (A ≠ 0 ∨ B ≠ 0) := by
  by_cases he : v/u ∈ O
  · obtain ⟨B,hB⟩ := Red.exists_of_mem he
    exact ⟨u,1,v/u,U,1,B,hn,(mul_one _).symm,(mul_div_cancel₀ v hn).symm,
      hu,Red.one O,hB,.inl one_ne_zero⟩
  have ht : v ≠ 0 := by
    rintro rfl
    exact he (by rw [zero_div]; exact O.zero_mem)
  have hr := Red.reciprocal he
  rw [inv_div] at hr
  exact ⟨v,u/v,1,V,0,1,ht,(mul_div_cancel₀ u ht).symm,(mul_one _).symm,
    hv,hr,Red.one O,.inr one_ne_zero⟩

variable {s t : ℕ → K}

theorem peel_mul (h : ℕ → K) (m n j : ℕ) (he : ∀ i, t i = a*s i) (i : ℕ) :
    peel h m n j t i = a*peel h m n j s i := by
  simp only [peel,he]
  ring

theorem low_two (s : ℕ → K) (u v z d : K) (i : ℕ) :
    low2 s (d*u) (d*v) (d^2*z) i = d^2*low2 s u v z i := by
  apply peel_mul _ _ _ _ (peel_mul _ _ _ _ _)
  intro j
  have h₁ (j : ℕ) := Single.move_factor (x:=s) (y:=s) (c:=1)
    (fun k => (one_mul _).symm) j 1 u v d
  simp only [force2,Single.move_factor h₁]
  ring

theorem low_three (s : ℕ → K) (u v z d : K) (i : ℕ) :
    low3 s (d*u) (d*v) (d^2*z) i = d^3*low3 s u v z i := by
  apply peel_mul _ _ _ _ (peel_mul _ _ _ _ (peel_mul _ _ _ _ _))
  intro j
  rw [Single.force_factor]
  unfold force3
  ring

theorem pair₂ (hu : u ≠ 0) (h : K[X]) (v z c : K) (i : ℕ) :
    row2 h.coeff u v z (u^2*c) i = u^2*row2 h.coeff 1 (v/u) (z/u^2) c i := by
  have he := low_two h.coeff 1 (v/u) (z/u^2) u (2+i)
  rw [mul_one,mul_div_cancel₀ _ hu,mul_div_cancel₀ _ (pow_ne_zero _ hu)] at he
  unfold row2
  rw [he]
  ring

theorem pair₃ (hu : u ≠ 0) (h : K[X]) (v z e : K) (i : ℕ) :
    row3 h.coeff u v z (u^3*e) i = u^3*row3 h.coeff 1 (v/u) (z/u^2) e i := by
  have he := low_three h.coeff 1 (v/u) (z/u^2) u (3+i)
  rw [mul_one,mul_div_cancel₀ _ hu,mul_div_cancel₀ _ (pow_ne_zero _ hu)] at he
  unfold row3
  rw [he]
  ring

def small2 (s : ℕ → K) (p q d z : K) (i : ℕ) :=
  low2 s (d*p) (d*q) z (2+i) / (37*38)

def small3 (s : ℕ → K) (p q d z : K) (i : ℕ) :=
  Single.divided s p q z d (3+i) / (31*32*33)

def rem2 (s : ℕ → K) (p q d z a : K) (i : ℕ) :=
  small2 s p q d z i - a*high2 s i

def rem3 (s : ℕ → K) (p q d z b : K) (i : ℕ) :=
  small3 s p q d z i - b*high3 s i

structure Linked (h : K[X]) (p q d z a b : K) : Prop where
  two : ∀ i < 10, rem2 h.coeff p q d z a i = 0
  three : ∀ i < 9, rem3 h.coeff p q d z b i = 0
  six : ∀ i < 6, combine h.coeff (fun j => rem2 h.coeff p q d z a (10+j))
    (fun j => rem3 h.coeff p q d z b (9+j)) p q i = 0

theorem linked (y : Simultaneous h (v/u) (z/u^2) c e) (hu : u ≠ 0)
    (hd : d ≠ 0) (hp : u = d*p) (hq : v = d*q) :
    Linked h p q d z (u^2*c) (u^3*e/d) := by
  have hs (i : ℕ) : rem2 h.coeff p q d z (u^2*c) i =
      u^2*row2 h.coeff 1 (v/u) (z/u^2) c i := by
    rw [← pair₂ hu,rem2,small2,← hp,← hq]
    rfl
  have ht (i : ℕ) : d*rem3 h.coeff p q d z (u^3*e/d) i =
      u^3*row3 h.coeff 1 (v/u) (z/u^2) e i := by
    rw [← pair₃ hu,rem3,small3,row3,hp,hq,Single.divided_eq]
    field_simp
  constructor
  · intro i hi
    rw [hs,y.two i hi,mul_zero]
  · intro i hi
    exact (mul_eq_zero.mp ((ht i).trans (by rw [y.three i hi,mul_zero]))).resolve_left hd
  intro i hi
  have he := y.six i hi
  have hl : (fun j => rem2 h.coeff p q d z (u^2*c) (10+j)) =
      (fun j => u^2*row2 h.coeff 1 (v/u) (z/u^2) c (10+j)) := funext fun _ => hs _
  have hr : (fun j => rem3 h.coeff p q d z (u^3*e/d) (9+j)) =
      (fun j => u^3/d*row3 h.coeff 1 (v/u) (z/u^2) e (9+j)) := by
    funext j
    apply mul_left_cancel₀ hd
    rw [ht,← mul_assoc,mul_div_cancel₀ _ hd]
  have hp' : p = u/d := (eq_div_iff hd).mpr ((mul_comm _ _).trans hp.symm)
  have hq' : q = v/d := (eq_div_iff hd).mpr ((mul_comm _ _).trans hq.symm)
  rw [hl,hr]
  unfold combine at he ⊢
  simp only [Joint.conv_scale,one_mul] at he ⊢
  rw [hp',hq']
  convert congrArg (fun a => u^3/d*a) he using 1
  · field_simp
  simp

structure Window (O : ValuationSubring K) (h : K[X]) (p q d z a b : K)
    (A B D Z : ResidueField O) : Prop where
  root : Match (Red O) 55 h.coeff (shape (ResidueField O))
  first : h.coeff 1 = 5
  one : h.coeff 0 = 1
  rp : Red O p A
  rq : Red O q B
  rd : Red O d D
  rz : Red O z Z
  active : A ≠ 0 ∨ B ≠ 0
  live : D ≠ 0 ∨ Z ≠ 0
  nz : d*p ≠ 0
  link : Linked h p q d z a b
  origin : ∃ f g c e, Setup O f g h (d*p) (d*q) z c e (D*A) (D*B) Z

theorem window (y : Setup O f g h u v z c e U V Z) :
    ∃ p q d a b A B D, Window O h p q d z a b A B D Z ∧ U = D*A ∧ V = D*B := by
  obtain ⟨d,p,q,D,A,B,hd,rfl,rfl,hr,hp,hq,hv⟩ := choose y.ru y.rv y.nz
  obtain rfl := y.ru.eq (hr.mul hp) rfl
  obtain rfl := y.rv.eq (hr.mul hq) rfl
  refine ⟨p,q,d,_,_,A,B,D,⟨y.root,y.first,y.sys.one,hp,hq,hr,y.rz,hv,?_,
    y.nz,linked y.sys y.nz hd rfl rfl,_,_,_,_,y⟩,rfl,rfl⟩
  by_cases h₀ : D = 0
  · exact .inr (by simpa only [h₀,zero_mul,ne_eq,not_true_eq_false,false_or] using y.live)
  exact .inl h₀

end Thirteen

end J2.ThreeNinetyOne.Eleven
