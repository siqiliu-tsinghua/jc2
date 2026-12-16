module

public import J2.TwoFiftyFive.Nine.Reflect

/-! # The two leading layers after substituting t = u²z at the heavy orbit -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)
variable {r s : ℤ} {B : K}

def focus (r : ℤ) := reindex (K := K) cornerWt r 0

theorem focus_entry (hp : Bound cornerWt P r) (he : (i:ℤ) = r+2*j+m) :
    entry (focus r P) i j = entry P j m := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,focus,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_inward] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_inward]
  have iff' : idx (r-(-(2*(d 0:ℤ)+1*d 1))).toNat (d 0) = idx i j ↔ d = idx j m := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [iff']

theorem focus_bound (P : Plane K) (r : ℤ) (i n : ℕ) (hn : (i:ℤ) < r+2*(n+1)) :
    (coeffX (focus r P) i).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hh
  obtain ⟨d,_,he⟩ := reindex_hit (mem_support_iff.mpr hh)
  simp only [idx_eq_iff,wt_inward] at he
  omega

theorem ExchangeRows.starts [CharZero K] (h : ExchangeRows e P T a D)
    (hf : border P = f^e) (hm : f.Monic) (ha : f.rootMultiplicity a = 9) :
    Starts (center (a^2) (cross (↑(5*e:ℕ)) T)) (9*e) := by
  open Polynomial in
    have he := congrArg border h.pull_eq
    rw [map_mul,map_pow,border_y,border_lift,map_mul,map_pow,border_delta,border_pull,
      one_pow,one_mul,hf] at he
    have hn := pow_ne_zero e hm.ne_zero
    have hu := (mul_ne_zero_iff.mp (he.trans_ne hn)).2
    have hv : border (cross (↑(5*e:ℕ)) T) ≠ 0 := fun hz => hu (by rw [hz,zero_comp])
    apply row_center_starts hv
    have hd : (derivative (Polynomial.X^2 : K[X])).eval a ≠ 0 := by simp [h.nz]
    have hx : (Polynomial.X^e : K[X]).rootMultiplicity a = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot,h.nz])
    have hl := congrArg (fun p : K[X] => p.rootMultiplicity a) he
    rw [Polynomial.rootMultiplicity_mul (he.trans_ne hn),hx,zero_add,order_comp hv hd,
      Polynomial.eval_pow,Polynomial.eval_X,order_pow hm.ne_zero,ha,Nat.mul_comm e 9] at hl
    exact hl

theorem focus_unit (hp : Bound cornerWt P (-(m:ℤ))) (hs : Starts P m) :
    (border (focus (-(m:ℤ)) P)).coeff 0 ≠ 0 := by
  rw [border_coeff,← entry,focus_entry (m := m) hp (by omega)]
  exact mem_support_iff.mp hs.mem

end J2.TwoFiftyFive.Nine
