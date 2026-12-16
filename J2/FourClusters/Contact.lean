module

public import J2.FourClusters.Division

/-! # The first three rows of the two cubic remainders are proportional on each branch -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

theorem agree_unpad (h : Agree (n+3) (X^n*f) (X^n*g)) : Agree 3 f g := by
  unfold Agree at *
  rwa [pow_add,← mul_sub,mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero)] at h

theorem response_reduce {S D : K[X]} {m₀ : K} (hn : m₀ ≠ 0)
    (hl : Agree 3 (L*g) (C m₀*M)) (hd : Agree 3 D S)
    (h : Agree 3 (C (D.eval 0)*(L*g)) (C (L.eval 0*g.eval 0)*D)) :
    Agree 3 (C (S.eval 0)*M) (C (M.eval 0)*S) := by
  have ht := at_zero hl (by decide)
  rw [eval_mul,eval_mul,eval_C] at ht
  have he := ((GD.Agree.refl _).mul hl.symm).trans (h.trans ((GD.Agree.refl _).mul hd))
  rw [ht,at_zero hd (by decide),map_mul,mul_assoc,mul_left_comm] at he
  unfold Agree at *
  rwa [← mul_sub,GD.xpow_cancel (by simpa using hn : (C m₀).eval 0 ≠ 0)] at he

theorem derivative_read (hp : P = U*H+x K^48*MvPolynomial.C c)
    (hh : H = U*T+x K^41*V) (h : X^64 ∣ atCurve f U) :
    Agree 44 (atCurve f (pderiv 1 P))
      (X^41*(atCurve f (pderiv 1 U)*atCurve f V)) := by
  have he : pderiv 1 P = U*(pderiv 1 H+pderiv 1 U*T)+x K^41*(pderiv 1 U*V) := by
    rw [hp,map_add,MvPolynomial.pderiv_mul]
    have hz : pderiv 1 (x K^48*MvPolynomial.C c) = 0 := by simp [x]
    rw [hz,hh]; ring
  unfold Agree
  rw [he,map_add,map_mul,map_mul,map_pow,atCurve_x,map_mul,add_sub_cancel_right]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 44 ≤ 64)).trans h) _

theorem value_read (hq : Q = U*R+x K^61*W) (h : X^64 ∣ atCurve f U) :
    Agree 64 (atCurve f Q) (X^61*atCurve f W) := by
  unfold Agree
  rw [hq,map_add,map_mul,map_mul,map_pow,atCurve_x,add_sub_cancel_right]
  exact dvd_mul_of_dvd_left h _

/-- The denominator derivative and the two cubics are evaluated on the
same branch, with the original sign of the Jacobian. -/
structure Contact (J m₀ v : K) (F M S : K[X]) : Prop where
  slope : F.eval 0*v = m₀
  law : Amplitude J v (F.eval 0*M.eval 0) (S.eval 0)
  parallel : Agree 3 (C (S.eval 0)*M) (C (M.eval 0)*S)

theorem Lifted.contact (l : Lifted U ζ η) (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ)
    (hp : P = U*H+x K^48*MvPolynomial.C c)
    (hh : H = U*T+x K^41*V) (hq : Q = U*R+x K^61*W) (i : Fin 4) :
    Contact J (mass ζ μ) ((μ i).eval 0) (atCurve (ζ i) (pderiv 1 U))
      (atCurve (ζ i) V) (atCurve (ζ i) W) := by
  obtain ⟨L,D,ha,hr,he⟩ := (h.points i).jet
  obtain ⟨_,hl,hd⟩ := he _ (l.close i)
  have h₁ : Agree 3 L (atCurve (ζ i) (pderiv 1 U)*atCurve (ζ i) V) := by
    have ht := agree_unpad (n := 41) (hl.symm.trans (derivative_read hp hh (l.root i)))
    exact ht.trans (((congr_curve (l.close i) _).mul (congr_curve (l.close i) _)).lower (by decide))
  have h₂ : Agree 3 D (atCurve (ζ i) W) :=
    (agree_unpad (n := 61) (hd.symm.trans (value_read hq (l.root i)))).trans
      ((congr_curve (l.close i) _).lower (by decide))
  have h₃ := (q.slope i).lower (by decide : 3 ≤ 7)
  have h₄ := at_zero h₃ (by decide)
  rw [eval_mul,eval_C] at h₄
  refine ⟨h₄,?_,response_reduce h.mass_ne ?_ h₂ hr⟩
  · rw [at_zero h₁ (by decide),eval_mul,at_zero h₂ (by decide)] at ha
    exact ha
  apply (h₁.mul (.refl _)).trans
  rw [mul_right_comm]
  exact h₃.mul (.refl _)

end J2.FourClusters
