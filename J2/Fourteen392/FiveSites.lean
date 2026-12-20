module

public import J2.Fourteen392.Fixed
public import J2.Fourteen392.FormKnown

/-! # 五个近单根的两类消元 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open scoped Classical

variable {K : Type*} [Field K] {F G : K[X]} {z : K}

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [CharP K 29] {ι : Type*} {S : Finset ι} {Y v : ι → K} {k : ℕ}

open ClockReduction FivePairs

omit [CharP K 29] in
theorem bary_deriv {i : ι} (hi : i ∈ S) (hd : Set.InjOn Y (S : Set ι)) :
    bary S Y i * Y i * (derivative (sites S Y)).eval (Y i) = -(sites S Y).eval 0 := by
  rw [sites_derivative Y hi,sites_split Y hi,eval_mul,eval_sub,eval_X,eval_C,
    zero_sub,neg_mul,neg_neg,bary,gap,mul_right_comm]
  rw [← Finset.prod_mul_distrib,sites,eval_prod,mul_comm _ (Y i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  rw [eval_sub,eval_X,eval_C,zero_sub,← neg_sub (Y j) (Y i),mul_neg,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (fun he => hn (hd hj hi he)))]

def fivePoly (b : K) : K[X] :=
  X^5+20*X^4+C (16+20*b)*X^3+C (9+3*b)*X^2+
    C (2+27*b+16*b^2)*X+C (18+8*b+27*b^2)

theorem Support.five (h : Support 5 2 F G) :
    ∃ b : K, F = fivePoly b ∧ (b = 7 ∨ b^2+18*b+20 = 0) := by
  have a : G.coeff 1 = 1 := by
    rcases h.scale with h₁|h₀
    · exact h₁
    change G.coeff 1 = 0 at h₀
    exact (h.nf (by rw [h.rowsFive.solve.val5,h₀]; ring)).elim
  have hs := h.rowsFive.solve
  rw [a] at hs
  obtain ⟨u,v,w,t,r,s⟩ := hs
  have hf := h.left.coeff_natDegree
  rw [h.df] at hf
  refine ⟨G.coeff 0,?_,?_⟩
  · conv_lhs => rw [F.as_sum_range_C_mul_X_pow,h.df]
    norm_num [fivePoly,Finset.sum_range_succ,map_ofNat,u,v,w,t,r,hf]
    ring
  let b := G.coeff 0
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  have he : (b-7)*(b^2+18*b+20) = 0 := by
    dsimp [b]
    linear_combination 13*s-(4*(G.coeff 0)^3+5*(G.coeff 0)^2+5*G.coeff 0+12)*hp
  exact (mul_eq_zero.mp he).imp_left sub_eq_zero.mp

theorem split_ten {b : K} (hb : b^2+18*b+20 = 0) (hz : (fivePoly b).eval z = 0) :
    z^(29^10 : ℕ) = z := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  simp only [fivePoly,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat] at hz
  let A := z^5+20*z^4+16*z^3+9*z^2+z
  let B := 20*z^3+3*z^2+15
  have he : A+B*b = 0 := by
    dsimp only [A,B]
    linear_combination hz-(16*z+27)*hb+(9*b*z+17*b+11*z+18)*hp
  apply Frob.siteTen
  linear_combination (A-B*(18+b))*he+B^2*hb+
    (-z^9-2*z^8+228*z^7-61*z^6+57*z^5+206*z^4-263*z^3+22*z^2+10*z-155)*hp

theorem five_seven : fivePoly (7:K) = X^5+20*X^4+11*X^3+X^2+18*X+5 := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  have hp' : (29:K[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) hp
  norm_num [fivePoly,map_ofNat]
  linear_combination (5*X^3+X^2+33*X+48)*hp'

theorem split_four {b y : K} (hz : (fivePoly (7:K)).eval z = 0)
    (hb : b*z*(derivative (fivePoly (7:K))).eval z = -(fivePoly (7:K)).eval 0)
    (hy : y^3 = b^4) : y^(29^4 : ℕ) = y := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  rw [five_seven] at hz hb
  norm_num [derivative_mul,derivative_pow] at hz hb
  have hd : z*(5*z^4+80*z^3+33*z^2+2*z+18) ≠ 0 := by
    intro he
    have hn : (5:K) ≠ 0 := by
      intro h
      have h₁ : (1:K) = 0 := by linear_combination 6*h-hp
      exact one_ne_zero h₁
    apply hn
    linear_combination hb-b*he
  have hu : b = 20*z^2+20*z+24 := by
    apply mul_right_cancel₀ hd
    linear_combination hb-(13*z^2+19*z+1)*hz-
      (3*z^7+49*z^6+64*z^5+82*z^4+32*z^3+11*z)*hp
  have h : b^235760 = 1 := by
    apply Frob.baryPow
    rw [hu]
    linear_combination (24*z^5+17*z^4+5*z^3+13*z^2+14*z+9)*hz+
      (110344*z^10+551707*z^9+1919979*z^8+4369644*z^7+7782318*z^6+
       10370453*z^5+11055182*z^4+8820732*z^3+5460726*z^2+2216012*z+596706)*hp
  rw [show (29^4 : ℕ) = 3*235760+1 by decide,pow_succ,pow_mul,hy,pow_right_comm,h,one_pow,one_mul]

theorem noFive (h : Support 5 2 (sites S Y) G) (hd : Set.InjOn Y (S : Set ι))
    (hv : ∀ i ∈ S, v i^3 = bary S Y i^4)
    (hc : Quartic (2*(∑ i ∈ S, v i)^3)) : False := by
  obtain ⟨b,hf,rfl|hb⟩ := h.five
  · refine avoid_four hc fun i hi => split_four (z := Y i) ?_ ?_ (hv i hi)
    · rw [← hf,sites_eval Y hi]
    rw [← hf]
    exact bary_deriv hi hd
  apply avoid_sites (k:=10) hc hv (by decide) (by decide)
  intro i hi
  apply split_ten hb
  rw [← hf,sites_eval Y hi]

end J2.Fourteen392
