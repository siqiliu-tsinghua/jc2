module

public import J2.Seven360.Fourth.Clock.Integral

/-! # Transporting the endpoint equations to the residue field -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


open Good IsLocalRing TwoTwentyEight.Angular

variable {A : ValuationSubring K} {u' v' ρ' : ResidueField A}
    {σ τ : ℕ → K} {i j : Fin 5} {ρ : K}

def sample (σ : ℕ → K) : Sample K :=
  ⟨value σ 257,value σ 101*value σ 197,value σ 257*value σ 271-(value σ 269)^2,
    value σ 257*(value σ 269-value σ 271)⟩

structure Recognized (A : ValuationSubring K) (x : Sample K) (y : Sample (ResidueField A)) :
    Prop where
  k : Red A x.k y.k
  ν : Red A x.ν y.ν
  D : Red A x.D y.D
  F : Red A x.F y.F

theorem recognized (h : Read A σ i) : Recognized A (sample σ) (fromMark _ i) :=
  ⟨h.z,h.p7.mul h.q10,(h.z.mul h.l7).sub (h.l6.pow 2),h.z.mul (h.l6.sub h.l7)⟩

theorem Recognized.H {x : Sample K} {y : Sample (ResidueField A)} (h : Recognized A x y) :
    Red A x.H y.H :=
  ((Red.ofNat A 22).mul h.D).add ((Red.ofNat A 7).mul h.F)

theorem Recognized.B {x : Sample K} {y : Sample (ResidueField A)} (h : Recognized A x y) :
    Red A x.B y.B :=
  ((Red.ofNat A 24).mul h.D).add ((Red.ofNat A 23).mul h.F)

theorem transport [CharP (ResidueField A) 5189]
    (x : Read A σ i) (y : Read A τ j) (hr : Red A ρ ρ') (hu : Red A u u') (hv : Red A v v')
    (hρ : ρ' ≠ 0) (h : Slopes (sample σ) (sample τ) ρ u v t) :
    ∃ a, Slopes (fromMark _ i) (fromMark _ j) ρ' u' v' a := by
  have a := recognized x
  have b := recognized y
  have hd := (marks_ok (K := ResidueField A) j).2.2.1
  have hs := a.D.divide ((hr.pow 2).mul b.D) (mul_ne_zero (pow_ne_zero _ hρ) hd) (t^12)
    (by rw [mul_right_comm,h.area])
  obtain ⟨r,ht,_⟩ := hs.root (by decide : 0 < 12)
  have h₁ := Red.ofNat A 13
  exact ⟨r,a.ν.eq (((hr.pow 5).neg.mul (ht.pow 17)).mul b.ν) h.angle,
    a.D.eq (((hr.pow 2).mul (ht.pow 12)).mul b.D) h.area,
    ((a.H.mul a.k).mul hu).eq ((a.B.mul a.k).sub
      ((((h₁.mul a.F).mul b.k).mul hr).mul (ht.pow 5))) h.left,
    (((b.H.mul b.k).mul hv).mul (ht.pow 5)).eq
      ((((b.B.neg.mul b.k).mul hr).mul (ht.pow 5)).add ((h₁.mul b.F).mul a.k)) h.right⟩

end Clock

end Fourth

end J2.Seven360
