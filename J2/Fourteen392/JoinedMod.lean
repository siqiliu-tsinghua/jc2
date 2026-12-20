module

public import J2.Fourteen392.JetMod

/-! # 保留非零解的同时特化 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good IsLocalRing Orbit360
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {A S B : K[X]} {a z t d h η J s j₀ j₁ z₀ z₁ : K} {g k M w : ℕ → K}
    {A₀ S₀ : Polynomial (ResidueField O)} {a₀ z' t₀ d₀ h₀ η₀ J₀ : ResidueField O}
    {g₀ k₀ M₀ w₀ : ℕ → ResidueField O}

structure Compatible (A : K[X]) (J : K) (M : ℕ → K) : Prop where
  nonzero : A.eval 1 ≠ 0
  exists_joint : ∃ S η z₀ z₁ j₁ d t g k, η ≠ 0 ∧ (t ≠ 0 ∨ d ≠ 0 ∨ S ≠ 0) ∧
    Joined A S (A.eval 1) η z₀ z₁ J j₁ d t g k M

variable [CharP (ResidueField O) 29]

theorem Joined.reduce (hl : Joined A S h η z₀ z₁ j₀ j₁ d t g k M)
    (ha : RedPoly O A A₀) (hs : RedPoly O S S₀) (hh : A.eval 1 = h) (hn : A₀.eval 1 ≠ 0)
    (hd : Red O d d₀) (ht : Red O t t₀) (hne : t₀ ≠ 0 ∨ d₀ ≠ 0 ∨ S₀ ≠ 0)
    (hm : ∀ i ≤ 4, Red O (M i) (M₀ i)) :
    ∃ J₀, Red O j₀ J₀ ∧ J₀ ≠ 0 ∧ Compatible A₀ J₀ M₀ := by
  have hr : Red O h (A₀.eval 1) := hh ▸ ha.eval (Red.one _)
  obtain ⟨x,a,hx,hex,h₀,ha₀⟩ := LinearJet.red_angle hl.left O
  obtain ⟨y,b,hy,hey,h₁,hb₀⟩ := LinearJet.red_angle hl.right O
  obtain ⟨r,hη,hr₁⟩ := (((hr.pow 7).mul h₁).divide h₀ ha₀ (η^9)
    (by rw [mul_comm,hl.scale])).root (by decide)
  have hnr : r ≠ 0 := fun he => by
    rw [he,zero_pow (by decide)] at hr₁
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hn) hb₀) ha₀ hr₁.symm
  obtain ⟨l,hL,hl'⟩ := hl.left.reduce hx hex h₀ ht hd (Red.zero O) ha hs
  obtain ⟨r',hR,hr'⟩ := hl.right.reduce hy hey h₁ ht
    ((((hr.inv hn).pow 2).mul (hη.pow 4)).mul hd) (Red.one O)
    ((hr.inv hn).const.mul ha) (hη.const.mul hs)
  refine ⟨a,h₀,ha₀,hn,_,_,_,_,_,_,_,_,_,hnr,hne,hs.degree hl.degree,hL,hR,
    ((hη.pow 9).mul h₀).eq ((hr.pow 7).mul h₁) hl.scale,fun i hi => ?_⟩
  refine Red.of_eq_zero (Red.add ((hη.pow 3).mul ((hl' _ (by omega)).add (ht.mul (hm i hi))))
    (hr.mul (sum_red ?_))) (hl.moment i hi)
  exact fun j _ => (Red.nat O _).mul (hr' _ (by omega))

theorem Joined.project [IsAlgClosed K] (hl : Joined A S h η z₀ z₁ j₀ j₁ d 1 g k M)
    (ha : RedPoly O A A₀) (hh : A.eval 1 = h) (hn : A₀.eval 1 ≠ 0)
    (hm : ∀ i ≤ 4, Red O (M i) (M₀ i)) :
    ∃ J₀, Red O j₀ J₀ ∧ J₀ ≠ 0 ∧ Compatible A₀ J₀ M₀ := by
  obtain ⟨s,_,_,_,ht,hd,hs,hne⟩ := joint_scale O S d
  have he := hl.smul s
  rw [mul_one] at he
  exact he.reduce ha hs hh hn hd ht hne hm

end J2.Fourteen392
