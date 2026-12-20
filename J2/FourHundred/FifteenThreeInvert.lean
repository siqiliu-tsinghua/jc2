module

public import J2.FourHundred.FifteenThreeAssemble
public import J2.Light.Lift
public import J2.Local.Reflect
import J2.FourHundred.AxisWeight
import J2.Residue.Division
import J2.Local.Improve
import J2.Approx.Nonzero

/-! # Reversing the regular branch at the light point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

def parameter (f : K[X]) : Plane K := along f+x K^4*y K

structure Inverse (f g L : K[X]) : Prop where
  small : g.natDegree ≤ 3
  nz : g.eval 0 ≠ 0
  arc : X^4 ∣ L-f.comp (X*L)
  inverse : x K^4 ∣ 1-parameter g*along L

theorem inverse_exists (h : f.eval 0 ≠ 0) : ∃ g L, Inverse f g L := by
  obtain ⟨L,hL,ha⟩ := Light.invert_arc f 4
  obtain ⟨u,v,he⟩ := invert_unit (hL.trans_ne h) 4
  obtain ⟨g,t,hg,ht⟩ := Axis.cut u
  have eq : 1-g*L = X^4*(v+t*L) := by rw [ht] at he; linear_combination he
  refine ⟨g,L,hg,?_,ha,?_⟩
  · intro hn
    have e := congrArg (Polynomial.eval 0) eq
    simp [hn] at e
  · use along (v+t*L)-y K*along L
    have e := congrArg (along (K:=K)) eq
    rw [map_sub,map_one,map_mul,map_mul,map_pow,along_X] at e
    unfold parameter
    linear_combination e

theorem lift_inverse (h : x K^4 ∣ 1-T*U) (n : ℕ) :
    ∃ I, x K^4 ∣ I-U ∧ x K^n ∣ 1-T*I := by
  suffices ∃ I, x K^4 ∣ I-U ∧ x K^(4+n) ∣ 1-T*I by
    obtain ⟨I,a,b⟩ := this
    exact ⟨I,a,(pow_dvd_pow _ (by omega : n ≤ 4+n)).trans b⟩
  induction n with
  | zero => exact ⟨U,by simp,h⟩
  | succ n ih =>
    obtain ⟨I,a,b⟩ := ih
    refine ⟨I+(1-T*I)*U,?_,?_⟩
    · rw [add_sub_right_comm]
      exact dvd_add a (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans b) U)
    · rw [show 1-T*(I+(1-T*I)*U) = (1-T*I)*(1-T*U) by ring,
        ← Nat.add_assoc,pow_succ]
      apply mul_dvd_mul b
      simpa using (pow_dvd_pow _ (by decide : 1 ≤ 4)).trans h

theorem recover (hp : Bound ordinary P ↑n) (hi : x K^n ∣ 1-T*U) :
    x K^n ∣ subst (x K) T (J2.turn ↑n P)-T^n*subst (x K*U) U P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro d hd
  have ht := hp d hd
  rw [wt_ordinary,degree_pair] at ht
  rw [turn_monomial,monomial_pair,monomial_pair,idx_left,idx_right,wt_ordinary,degree_pair,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y]
  have he : (↑n-(↑(d 0+d 1:ℕ):ℤ)).toNat+(d 0+d 1) = n := by omega
  have h₁ := sub_dvd_pow_sub_pow (1:Plane K) (T*U) (d 0+d 1)
  rw [one_pow] at h₁
  have h₂ := dvd_mul_of_dvd_right (hi.trans h₁)
    (MvPolynomial.C (P.coeff d)*x K^d 0*T^(↑n-(↑(d 0+d 1:ℕ):ℤ)).toNat)
  convert h₂ using 1
  rw [mul_pow,mul_pow,show T^n = T^(↑n-(↑(d 0+d 1:ℕ):ℤ)).toNat*T^(d 0+d 1) by
    rw [← pow_add,he],pow_add U]
  ring

theorem Panel.total (h : Panel P m f L) : Bound ordinary P ↑(20*m:ℕ) := by
  rw [show ordinary = dir 1 1 by funext i; simp [dir,ordinary]]
  exact h.degree

def Reversed (P R : Plane K) (m : ℕ) (g : K[X]) : Prop :=
  subst (x K) (parameter g) (J2.turn ↑(20*m:ℕ) P) = x K^(20*m)*R

theorem Panel.reverse {w : K[X]} (h : Panel P m f w) (a : Inverse f g L) :
    ∃ R, Reversed P R m g := by
  obtain ⟨I,hI,hi⟩ := lift_inverse a.inverse (20*m)
  obtain ⟨E,hE⟩ := hI
  have hd := map_dvd (subst (x K) E) (Light.deep_arc h.left a.arc)
  rw [subst_subst,map_pow,subst_x,map_mul,subst_x,map_add,subst_along,
    map_mul,map_pow,subst_x,subst_y,← show I = along L+x K^4*E by rw [← hE]; ring] at hd
  have ht := dvd_add (recover h.total hi) (dvd_mul_of_dvd_right hd (parameter g^(20*m)))
  rw [sub_add_cancel] at ht
  exact ht

theorem Frame.reversed_jac {w : K[X]} (h : Frame P Q f w J)
    (hp : Reversed P R 3 g) (hq : Reversed Q S 5 g) :
    jac R S = MvPolynomial.C J*parameter g := by
  have hj := turn_source_pow (m:=1) h.first.total h.second.total h.equation (by decide)
  have ht := localJac_subst_y 60 100 (J2.turn 60 P) (J2.turn 100 Q) (parameter g)
  have hd : MvPolynomial.pderiv 1 (parameter g) = x K^4 := by
    simp [parameter,along_dy,x,y]
  change localJac 60 100 (J2.turn 60 P) (J2.turn 100 Q) = _ at hj
  change subst (x K) _ (J2.turn 60 P) = x K^60*R at hp
  change subst (x K) _ (J2.turn 100 Q) = x K^100*S at hq
  rw [hj,hp,hq,map_mul,subst_C,map_mul,map_pow,subst_x,pow_one,subst_y,hd,map_neg] at ht
  have ha := localJac_pad (by decide : (0:ℤ) ≤ 100) 60 (x K^60*R) S
  have hb := localJac_pad (by decide : (0:ℤ) ≤ 60) 0 S R
  norm_num at ha hb
  rw [ha,localJac_swap,hb,localJac_swap 0 0 S R,
    show localJac 0 0 R S = -(x K*jac R S) by
      simp only [localJac,radial,jac,Int.cast_zero]; ring] at ht
  apply mul_left_cancel₀ (show x K^161 ≠ 0 by simp [x])
  linear_combination -ht

end J2.FourHundred.FifteenThree
