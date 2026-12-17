module

public import J2.PowerTrace.Sparse
public import J2.Residue.SelectRational
public import J2.RatioMoment.Table

/-! # A single residue of a quotient with independent numerator and denominator powers -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue Moment MomentOrder Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f : K[X]} {z J : K}
    {r s D c B γ E F i N p q k l : ℕ}

theorem zero (t : Data r s D c B γ P Q R f J)
    (hm : 0 < r*B) (hg : 0 < γ)
    (he : r*D+E = r*B*γ) (hf : s*D+F = s*B*γ)
    (hc : ((γ:ℤ)-c)*↑(r*B:ℕ) ≤ E) (hp : 0 < p)
    (hi : s*D*q*(p*(r*B))+p*(r*D) < i*(p*(r*B))+p*(r*D)*(p*(r*B))) (N : ℕ) :
    AtIndex (P^p) (Q^q) (p*(r*B)) N i 0 := by
  have hh := t.bound
  rw [add_mul] at hh
  obtain ⟨_,u,hr,hc'⟩ := reverse_ratio t.table hm hg t.source (by omega) he hf hc hp q
  have hv := reverse_test (E := p*(r*D)) (F := s*D*q) (N := N) u
    (Nat.mul_pos hp hm) hg hr (by rw [← mul_add,he]; ring)
    (by rw [← add_mul,hf]; ring) hc' (natDegree_X_pow 0) (monic_X_pow 0)
    (i := i) (by simpa using hi) (by intro w hw; omega)
  rwa [map_pow, pow_zero, one_mul] at hv

theorem single (t : Data r s D c B γ P Q R f J)
    (hz : f.rootMultiplicity z = k) (hl : ∀ w, w ≠ z → f.rootMultiplicity w ≤ l)
    (hk : 0 < p*(r*k)) (hB : p*(r*k) < p*(r*B))
    (hp : 0 < p) (hn : i+2*(p*(r*D)) < N)
    (hc : (c:ℤ)*↑(p*(r*l):ℕ) ≤ ↑(p*(r*D):ℕ))
    (hd : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*(r*l):ℕ) < ↑(p*(r*D):ℕ))
    (hv : AtIndex (P^p) (Q^q) (p*(r*B)) N i 0) :
    Value ((center z P)^p) ((center z Q)^q) (p*(r*k)) N i 0 := by
  obtain ⟨U,V,h,he⟩ := hv
  have hb := h.border_of_degree (by omega) (t.table.monic.pow p).border_monic
    (t.table.monic.pow p).border_degree (one_ne_zero (α := K)) (by simp)
  have hr (w : K) : (border U).rootMultiplicity w = p*(r*f.rootMultiplicity w) := by
    rw [hb,map_pow,t.first,order_pow (pow_ne_zero _ t.monic.ne_zero),order_pow t.monic.ne_zero]
  have hs := ((t.source.power q).denominator hp)
  have ht := h.select_rational (z := z) (by rw [hr,hz]) hk hB hn hs (by
    intro w hw _
    rw [hr]
    have hle := Int.ofNat_le.mpr (Nat.mul_le_mul_left p (Nat.mul_le_mul_left r (hl w hw)))
    refine ⟨(mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg c)).trans hc,?_⟩
    by_cases ha : 0 ≤ (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)
    · exact (mul_le_mul_of_nonneg_left hle ha).trans_lt hd
    have hh := mul_nonpos_of_nonpos_of_nonneg (not_le.mp ha).le
      (Int.natCast_nonneg (p*(r*f.rootMultiplicity w)))
    have hh' := Nat.mul_pos hp (Nat.mul_pos (Nat.zero_lt_of_lt t.left) t.dp)
    omega)
  rwa [he,map_pow,map_pow] at ht

end J2.RatioMoment
