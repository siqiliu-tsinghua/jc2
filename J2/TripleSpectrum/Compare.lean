module

public import J2.TripleSpectrum.Change

/-! # Comparison of two simple cubic sections through their common spectrum -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

open GD

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}
    {p q D' L' : K[X]} {f : ℕ → K}

def common (f : ℕ → K) (S : K[X]) :=
  ∑ i ∈ Finset.range 9, C (f i)*X^i*S^(9-i)

theorem same (hp : p.natDegree ≤ 5) (hq : q.natDegree ≤ 5)
    (hS : S.eval 0 = 1) (hh : Agree 10 S T)
    (h₁ : Agree 10 (p*S^4) (common f S+X^9*C u))
    (h₂ : Agree 10 (q*T^4) (common f T+X^9*C v)) : u = v := by
  have he : Agree 10 (common f T) (common f S) :=
    agrees_sum (fun _ _ => (Agree.refl _).mul (hh.symm.pow _))
  have ht : Agree 10 (q*S^4) (common f S+X^9*C v) :=
    ((Agree.refl q).mul (hh.pow 4)).trans (h₂.trans (he.add (Agree.refl _)))
  have hd := h₁.sub ht
  rw [← sub_mul,add_sub_add_left_eq_sub,← mul_sub,← map_sub] at hd
  have hz : X^9 ∣ p-q :=
    (xpow_cancel (f := S^4) (by simp [hS])).mp (by
      rw [mul_comm]
      exact (hd.lower (by decide : 9 ≤ 10)).dvd (dvd_mul_right _ _))
  have he' := eq_zero_of_dvd_of_natDegree_lt hz (by
    rw [natDegree_X_pow]
    exact natDegree_sub_le .. |>.trans_lt (by omega))
  have hx := hd.coeff (by decide : 9 < 10)
  rw [he',zero_mul,coeff_zero,coeff_mul_C,coeff_X_pow_self,one_mul] at hx
  exact sub_eq_zero.mp hx.symm

theorem Change.cube (h : Change D L) (g : Expansion U V H F T f)
    (hu : (point u U).natDegree ≤ 3) :
    Agree 10 ((turn D L 1 (point u H))^3) (fixed D 3 (point u U)) := by
  have hx := (turned (point_agree g.cube u).symm D L 3).trans (h.evaluated hu)
  simpa only [map_pow,turn,pow_one,pow_comp,mul_pow] using hx

theorem Change.trace (h : Change D L) (g : Expansion U V H F T f)
    (hv : (point u V).natDegree ≤ 5) :
    let Y := turn D L 1 (point u H)
    Agree 10 (fixed D 5 (point u V)*Y^4) (common f Y+X^9*C (T.eval u)) :=
  ((h.evaluated hv).symm.mul (Agree.refl _)).trans (h.transform g u)

/-- Two equal cubic sections force the same primitive value since
their quintic companions have no terms of degrees six through nine. -/
theorem compare [CharZero K] (h : Regular A B U V z J) (g : Expansion U V H F T f)
    (hu : (cubic z).IsRoot u) (hv : (cubic z).IsRoot v)
    (hD : Change D L) (hD' : Change D' L')
    (he : fixed D 3 (point u U) = fixed D' 3 (point v U)) :
    T.eval u = T.eval v := by
  have ha := hD.value (point_zero g.unit u) 1
  have hb := hD'.value (point_zero g.unit v) 1
  have hx := hD.cube g (point_degree h.left hu)
  rw [he] at hx
  have hy := hD'.cube g (point_degree h.left hv)
  exact same (hD.degree _ _) (hD'.degree _ _) ha (cube_match ha hb (hx.trans hy.symm))
    (hD.trace g (point_degree h.right hu)) (hD'.trace g (point_degree h.right hv))

theorem primitive [CharZero K] (hn : J ≠ 0) (hz : z ≠ 0)
    (ht : 3*derivative T = C J*cubic z) : T.eval z ≠ T.eval 0 := by
  let p : K[X] := 12*T-C J*(X^4-2*C (z^2)*X^2)
  have hp : derivative p = 0 := by
    unfold p
    norm_num [derivative_mul,derivative_pow,map_ofNat]
    rw [cubic,map_pow] at ht
    linear_combination 4*ht
  have he : p.eval z = p.eval 0 := by
    rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hp),eval_C,eval_C]
  intro hu
  simp only [p,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,hu] at he
  apply mul_ne_zero hn (pow_ne_zero 4 hz)
  linear_combination he

end J2.TripleSpectrum
