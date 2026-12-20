module

public import J2.Sixteen400.Correction
public import J2.Residue.Linear

/-! # The weighted residue of a double pole over a simple root -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

private theorem at_origin (hg : g.eval 0 ≠ 0) (hp : border P = (X*g)^3)
    (hq : border Q = X*g*q) (hv : Value P Q 3 N 0 v) (hn : 0 < N) :
    g.eval 0^3*v = g.eval 0*(derivative q).eval 0-2*(derivative g).eval 0*q.eval 0 := by
  obtain ⟨B,R,hw,hb,rfl⟩ := hv
  obtain ⟨V,L,Z,T,_,h₁,h₂⟩ := hw.data
  have hp' := border_of_pad h₁ hn
  have hq' := border_of_pad h₂ hn
  rw [map_mul,hb,hp,mul_pow] at hp'
  have he := mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) hp'
  rw [map_add,map_mul,map_mul,hb,← he,hq] at hq'
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr (show (border R).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero]
    simpa [hg] using (congrArg (eval 0) hq').symm)
  have hx : g*q = r*g^3+border L*X^2 := by
    apply mul_left_cancel₀ X_ne_zero
    rw [hr] at hq'
    linear_combination hq'
  have hq₀ : q.eval 0 = r.eval 0*g.eval 0^2 := by
    apply mul_left_cancel₀ hg
    have h₀ := congrArg (eval 0) hx
    simp at h₀
    linear_combination h₀
  have hd := congrArg (eval 0) (congrArg (derivative (R := K)) hx)
  have hd' : (derivative r).eval 0 = r.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp
  norm_num [derivative_mul,derivative_pow,hd'] at hd
  rw [entry,← border_coeff,hr,show 3-1 = 1+1 by rfl,coeff_X_mul]
  linear_combination -hd+3*(derivative g).eval 0*hq₀

private theorem at_point (hf : f ≠ 0) (hz : f.rootMultiplicity z = 1) (hp : border P = f^3)
    (hq : border Q = f*q) (hv : Value (center z P) (center z Q) 3 N 0 v) (hn : 0 < N) :
    (derivative f).eval z^3*v = (derivative f).eval z*(derivative q).eval z-
      (derivative (derivative f)).eval z*q.eval z := by
  obtain ⟨g,hg,hg'⟩ := order_factor hf z
  rw [hz,pow_one] at hg
  let G := g.comp (X+C z)
  have he : f.comp (X+C z) = X*G := by rw [hg,mul_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have h := at_origin (g := G) (q := q.comp (X+C z)) (by simp [G,hg'])
    (by rw [border_center,hp,pow_comp,he]) (by rw [border_center,hq,mul_comp,he]) hv hn
  rw [hg]
  simp [derivative_mul,derivative_comp,G] at h ⊢
  linear_combination h

theorem Correction.read (h : Correction P Q f W p J) (hf : f ≠ 0)
    (hz : f.rootMultiplicity z = 1) (hp : border P = f^3)
    (hv : Value (center z P) (center z (y K*Q)) 3 N 7 v) (hn : 7 < N) :
    (derivative f).eval z^3*(3*v) = (derivative f).eval z*(p.eval z+z*(derivative p).eval z)-
      (derivative (derivative f)).eval z*(z*p.eval z) := by
  obtain ⟨L,D,hD,hd⟩ := h.ratio
  have hh : Value (center z P) (x K^7*center z (y K*D)) 3 N 7 (3*v) := by
    have he : x K^7*center z (y K*D) =
        MvPolynomial.C (3:K)*center z (y K*Q)-center z P*center z (y K*L) := by
      have e := congrArg (center z) hD
      rw [map_sub,map_mul,map_ofNat,map_mul,map_mul,map_pow,show center z (x K) = x K by simp [center]] at e
      rw [map_mul,map_mul,map_mul,map_ofNat]
      linear_combination -(center z (y K))*e
    rw [he]
    simpa only [Nat.add_zero,pow_zero,one_mul] using ((hv.pad 3 0).remove (center z (y K*L)))
  have hu := at_point (q := X*p) hf hz hp (by rw [map_mul,border_y,hd];ring) (hh.unpad hn) (by omega)
  simpa [derivative_mul] using hu

end J2.Sixteen400
