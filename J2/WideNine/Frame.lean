module

public import J2.WideNine.Infinity
public import J2.Residue.Directional

/-! # The even rows opposite the twenty-fivefold centre -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Moment TwoFiftyFive.Nine

variable {K : Type*} [Field K] {P Q R T U V W A B : Plane K}
    {f g D : Polynomial K} {a b α β z J : K} {m n e i j : ℕ}
open TwoTen.Ten (cross)
open TwoHundred.Seven (light reverse)

structure Frame (e : ℕ) (P R : Plane K) (D : K[X]) : Prop where
  diag : Bound (dir 1 1) P (↑(30*e:ℕ))
  inner : Bound (inward 1 2) P (-↑(25*e:ℕ))
  split : R = Cluster.focus 1 2 (25*e) P
  floor : Bound (inward 1 1) R (-↑e)
  rows : ∀ i, D^(15*e-i) ∣ coeffX (reverse (30*e) P) i

namespace Frame
variable (h : Frame e P R D)
include h

theorem bounds {t : Exponent} (ht : t ∈ (light e R).support) :
    t 0 ≤ 34*e ∧ t 1 ≤ e+t 0 ∧ 2*t 1 ≤ t 0+26*e ∧ 2 ∣ t 0 := by
  obtain ⟨v,hv,rfl⟩ := reindex_hit ht
  have hl := h.floor v hv
  rw [h.split] at hv
  obtain ⟨u,hu,rfl⟩ := reindex_hit (P := P) hv
  have hi := h.inner u hu
  have hd := h.diag u hu
  simp only [wt_inward,wt_dir,idx_left,idx_right,Nat.cast_one,Nat.cast_ofNat,mul_one,one_mul,
    Nat.cast_mul] at *
  omega

theorem box : Bound (axis 0) (light e R) (↑(2*(17*e):ℕ)) := by
  intro t ht
  rw [wt_axis]
  have := (h.bounds ht).1
  omega

theorem grid : Grid (light e R) 0 2 0 := by
  intro d hd
  simp only [Nat.cast_zero,zero_mul,sub_zero,Int.natCast_dvd_natCast]
  exact (h.bounds hd).2.2.2

theorem row (hi : i ≤ 17*e) :
    coeffX (light e R) (2*i) = coeffX (reverse (30*e) P) (17*e-i) := by
  ext j
  rw [coeffX_coeff,coeffX_coeff,h.split,light,Cluster.focus,TwoHundred.Seven.reverse]
  conv_lhs => rw [P.as_sum,map_sum,map_sum,entry,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,map_sum,entry,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hl := h.floor
  rw [h.split,Cluster.focus] at hl
  have h₁ := h.inner d hd
  have h₂ := h.diag d hd
  have h₃ := hl (idx (-((↑(1:ℕ):ℤ)*↑(25*e:ℕ))-wt (inward 1 2) d).toNat (d 1)) (by
    apply MvPolynomial.mem_support_iff.mpr
    have hp : Bound (dir (-2) (-1)) P (-↑(25*e:ℕ)) := h.inner
    have he := hp.dir_entry (by decide) (i := d 0) (j := d 1)
      (u := (-((↑(1:ℕ):ℤ)*↑(25*e:ℕ))-wt (inward 1 2) d).toNat)
      (by rw [wt_inward] at h₁ ⊢; omega)
    rw [entry,entry,idx_eta] at he
    simpa only [Nat.cast_one,Nat.cast_ofNat,one_mul,inward] using he.trans_ne (MvPolynomial.mem_support_iff.mp hd))
  rw [reindex_monomial,reindex_monomial,reindex_monomial,MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  simp only [idx_eq_iff,wt_inward,wt_dir,idx_left,idx_right,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,mul_one,one_mul] at *
  split <;> split <;> first | rfl | omega

theorem divisible (i : ℕ) : D^(i-2*e) ∣ coeffX (light e R) (2*i) := by
  rcases le_or_gt i (17*e) with hi|hi
  · rw [h.row hi,show i-2*e = 15*e-(17*e-i) by omega]
    exact h.rows _
  rw [h.box.coeffX_zero (by omega)]
  exact dvd_zero _

end Frame

end J2.WideNine
