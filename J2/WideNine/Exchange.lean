module

public import J2.WideNine.Frame
public import J2.GD.Flux.LightOrder

/-! # Building the two polynomials on the quadratic exchange -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Moment TwoFiftyFive.Nine

variable {K : Type*} [Field K] {P Q R T U V W A B : Plane K}
    {f g D : Polynomial K} {a b α β z J : K} {m n e i j : ℕ}
open TwoTen.Ten (cross)
open TwoHundred.Seven (light)
namespace Frame
variable (h : Frame e P R D)
include h

theorem light_bound : Bound TwoFiftyFive.Nine.w (light e R) e := by
  intro t ht
  have := (h.bounds ht).2.1
  rw [TwoFiftyFive.Nine.w,wt_dir]
  omega

theorem flip : y K^e*reindex TwoFiftyFive.Nine.w e 0 (light e R) = pull R := by
  have hl := h.light_bound
  have he : x K^e * light e R = subst (x K) (x K*y K) R := by
    have hx := reindex_unscaled 1 R
    rw [Nat.cast_one,pow_one] at hx
    rw [← hx,light,R.as_sum,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have hb := h.floor _ ht
    rw [reindex_term,reindex_term,← mul_assoc,mul_comm (x K^_) (MvPolynomial.C _),mul_assoc,
      ← mul_assoc (x K^_),← pow_add]
    rw [show e+(-(e:ℤ)-wt (inward 1 1) t).toNat = (0-wt (inward 1 1) t).toNat by omega]
  have hx : Bound TwoFiftyFive.Nine.w (x K) (-1) := bound_x _ _
  have ht := (hx.pow e).reindex_mul hl 0
  rw [he,show (e:ℤ)*(-1)+e = 0 by ring,hx.reindex_pow,flip_x,flip_pull] at ht
  exact ht.symm

theorem slope (hm : D.Monic) (hd : D.natDegree = 2)
    (he : Exchange.scale 2 D T = vertical D^(2*e)*light e R) :
    Slope T (5*e) (12*e) := by
  have hv (t : Exponent) (ht : t ∈ T.support) : t 1 ≤ 5*e ∧ t 0+t 1 ≤ 17*e := by
    have hu : (coeffX T (t 0)).coeff (t 1) ≠ 0 := by
      rw [coeffX_coeff,entry,idx_eta]
      exact MvPolynomial.mem_support_iff.mp ht
    have hn : coeffX T (t 0) ≠ 0 := fun hf => hu (by rw [hf,coeff_zero])
    have h₁ := le_natDegree_of_ne_zero hu
    have hg : D^(t 0)*coeffX T (t 0) = D^(2*e)*coeffX (light e R) (2*t 0) := by
      rw [← Exchange.row (by decide : 0 < 2),he,← map_pow,coeffX_vertical_mul]
    have hs : coeffX (light e R) (2*t 0) ≠ 0 := fun hh =>
      mul_ne_zero (pow_ne_zero _ hm.ne_zero) hn (by rw [hg,hh,mul_zero])
    have h₂ := coeff_natDegree.trans_ne (leadingCoeff_ne_zero.mpr hs)
    rw [coeffX_coeff] at h₂
    have h₃ := h.bounds (MvPolynomial.mem_support_iff.mpr h₂)
    simp only [idx_left,idx_right] at h₃
    have hh := congrArg natDegree hg
    rw [natDegree_mul (pow_ne_zero _ hm.ne_zero) hn,natDegree_mul (pow_ne_zero _ hm.ne_zero) hs,
      natDegree_pow,natDegree_pow,hd] at hh
    omega
  constructor
  · intro t ht
    rw [wt_axis]
    exact_mod_cast (hv t ht).1
  intro t ht
  rw [wt_dir]
  have := (hv t ht).2
  omega

theorem exchange (ha : a ≠ 0) (hm : D.Monic) (hd : D.natDegree = 2)
    (hr : Bound (inward 1 2) (center a R) (-↑(9*e:ℕ))) :
    ∃ T, ExchangeRows e R T a D ∧ Slope T (5*e) (12*e) ∧
      Exchange.scale 2 D T = vertical D^(2*e)*light e R := by
  obtain ⟨T,he⟩ := Exchange.inverse (k := 2*e) (by decide : 0 < 2) hm.ne_zero
    h.grid h.box h.divisible
  have hs := h.slope hm hd he
  refine ⟨T,⟨ha,hm,hd,hr,hs.height,?_⟩,hs,he⟩
  have hl := h.light_bound
  rw [← flip_scale hm hd hs.height,he,
    show (↑(5*e:ℕ):ℤ) = ↑(2*e:ℕ)*2+e by omega,
    ((vertical_w hd).pow _).reindex_mul hl,(vertical_w hd).reindex_pow,flip_D hm hd,← h.flip]
  ring

end Frame

end J2.WideNine
