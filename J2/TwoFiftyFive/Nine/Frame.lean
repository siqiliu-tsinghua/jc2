module

public import J2.TwoFiftyFive.Nine.Quadratic
public import J2.TwoHundred.Seven.Frame

/-! # The half-lattice rows for the degree ten and fifteen exchange -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f g : Polynomial K} {a J : K}
  {e i j : ℕ}

open TwoHundred.Seven (light reverse first_nonzero)

structure Frame (e : ℕ) (P : Plane K) (a : K) (g : Polynomial K) : Prop where
  diag : Bound (dir 1 1) P (↑(25*e:ℕ))
  inner : Bound (inward 5 1) P (-↑(5*e:ℕ))
  heavy : Bound (inward 1 2) (center a P) (-↑(9*e:ℕ))
  even : Congruent P 2 (25*e)
  lead : (border P).coeff e ≠ 0
  rows : ∀ i : ℕ, g^(10*e-i) ∣ coeffX (reverse (25*e) P) (2*i)

theorem Sheet.frames [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J) :
    ∃ D : Polynomial K, D.Monic ∧ D.natDegree = 2 ∧ Frame 2 P a D ∧ Frame 3 Q a D := by
  obtain ⟨D,hm,hd,hl,hr⟩ := h.rows
  have t := h.tie h.plus
  refine ⟨D,hm,hd,⟨h.hp.bound,h.leftBound,t.first,h.parityP,?_,hl⟩,
    ⟨h.hq.bound,h.rightBound,t.second,h.parityQ,?_,hr⟩⟩
  · rw [h.first]
    apply first_nonzero (pow_ne_zero _ h.monic.ne_zero)
    rw [order_pow h.monic.ne_zero,h.origin,mul_one]
  · rw [h.second]
    apply first_nonzero (pow_ne_zero _ h.monic.ne_zero)
    rw [order_pow h.monic.ne_zero,h.origin,mul_one]

namespace Frame

variable (h : Frame e P a g)
include h

theorem floor : Bound (inward 1 1) P (-(e:ℤ)) := by
  intro d hd
  have := h.inner _ hd
  simp only [wt_inward,neg_le_neg_iff,Nat.cast_mul,Nat.cast_ofNat,one_mul] at *
  omega

theorem bounds {m : Exponent} (hm : m ∈ (light e P).support) :
    m 0 ≤ 24*e ∧ m 0+4*m 1 ≥ 4*e ∧ m 1 ≤ e+m 0 ∧ 2 ∣ m 0 := by
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  have hi := h.inner _ hd
  have hb := h.diag _ hd
  have he := h.even _ hd
  have hl := h.floor _ hd
  rw [Nat.ModEq] at he
  simp only [wt_inward,wt_dir,idx_left,idx_right,mul_one,one_mul,Nat.cast_mul,
    Nat.cast_ofNat,neg_le_neg_iff] at *
  omega

theorem box : Bound (axis 0) (light e P) (↑(2*(12*e):ℕ)) := by
  intro d hd
  rw [wt_axis]
  exact_mod_cast (show d 0 ≤ 2*(12*e) by have := h.bounds hd; omega)

theorem grid : Grid (light e P) 0 2 0 := by
  intro d hd
  simp only [Nat.cast_zero,zero_mul,sub_zero,Int.natCast_dvd_natCast]
  exact (h.bounds hd).2.2.2

theorem flipped : reverse (25*e) P = reindex (dir 1 0) (↑(24*e:ℕ)) 1 (light e P) := by
  rw [P.as_sum,light,TwoHundred.Seven.reverse,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi := h.floor _ hm
  have hb := h.diag _ hm
  simp only [reindex_monomial,wt_dir,wt_inward,idx_left,idx_right,mul_one,mul_zero,
    one_mul,add_zero,Nat.cast_mul,Nat.cast_ofNat] at *
  congr 3
  omega

theorem row (hi : i ≤ 12*e) :
    coeffX (light e P) (2*i) = coeffX (reverse (25*e) P) (2*(12*e-i)) := by
  rw [h.flipped]
  ext j
  rw [coeffX_coeff,coeffX_coeff]
  have hb : Bound (dir 1 0) (light e P) (↑(24*e:ℕ)) := by
    intro d hd
    simp only [wt_dir,mul_one,mul_zero,add_zero]
    exact_mod_cast (h.bounds hd).1
  exact (hb.reindex_entry (by simp; omega)).symm

theorem divisible (i : ℕ) : g^(i-2*e) ∣ coeffX (light e P) (2*i) := by
  rcases le_or_gt i (12*e) with hi|hi
  · rw [h.row hi,show i-2*e = 10*e-(12*e-i) by omega]
    exact h.rows _
  rw [h.box.coeffX_zero (by omega)]
  exact dvd_zero _

theorem clear : x K^e * light e P = subst (x K) (x K*y K) P := by
  have he := reindex_unscaled 1 P
  rw [Nat.cast_one,pow_one] at he
  rw [← he,light,P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hb := h.floor _ hm
  rw [reindex_term,reindex_term,← mul_assoc,mul_comm (x K^_) (MvPolynomial.C _),mul_assoc,
    ← mul_assoc (x K^_),← pow_add]
  rw [show e+(-(e:ℤ)-wt (inward 1 1) m).toNat = (0-wt (inward 1 1) m).toNat by omega]

theorem initial : ∃ c : K, c ≠ 0 ∧ border (light e P) = C c*X^e := by
  have he : (border (light e P)).coeff e = (border P).coeff e := by
    have hr := h.row (i := 0) (by omega)
    simp only [mul_zero,Nat.sub_zero,coeffX_zero] at hr
    rw [hr,coeffX_coeff,border_coeff]
    exact h.diag.reindex_entry (i := 0) (j := e) (u := 2*(12*e)) (by simp; omega)
  refine ⟨_,h.lead,?_⟩
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  by_cases hi : i = e
  · subst i; rw [he,ite_eq_left rfl,mul_one]
  rw [ite_eq_right hi,mul_zero,border_coeff]
  by_contra hn
  have hh := h.bounds (MvPolynomial.mem_support_iff.mpr hn)
  simp only [idx_left,idx_right] at hh
  omega

end Frame

end J2.TwoFiftyFive.Nine
