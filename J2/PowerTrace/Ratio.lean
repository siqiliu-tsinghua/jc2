module

public import J2.PowerTrace.Direction
public import J2.PowerTrace.AtFace
public import J2.Poles.BoxMoment
public import J2.Residue.Single

/-! # Transporting a rational moment to the sole heavy site -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q H R T : Plane K} {z : K}
    {r s g M B u v D c k e N p q L A : ℕ} {F : Polynomial K}

open MvPolynomial in
theorem Branch.ratio_piece (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < p*(r*B)) (he : q*(s*D)+u = p*(r*D)+e)
    (hN : 0 < N) (hr : Fraction (P^p) (Q^q) (p*(r*B)) F R) :
    ∃ (U V T W : Plane K) (J : K),
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Piece (U^p) (V^q) T W (p*(r*B)) N ∧ border T = border (U^p) ∧
      Expansion (Polynomial.expand K v (slice R (p*(r*B)-1)))
        (Polynomial.expand K v (F*slice (P^p) (p*(r*B)))) (slice W (p*(r*B)-1)) e N := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have hL : Bound (mixed u v) (P^p) (↑(p*(r*D):ℕ)) := by
    rw [Nat.cast_mul]
    exact h.leading_left.bound.pow p
  have hR : Bound (mixed u v) (Q^q) (↑(q*(s*D):ℕ)) := by
    rw [Nat.cast_mul]
    exact h.leading_right.bound.pow q
  have htop := hp.pow p
  rw [← Nat.cast_mul] at htop
  have ht : (slice (MvPolynomial.C (a^p)*reindex (mixed u v) (↑(p*(r*D):ℕ)) 1 (P^p))
      (p*(r*B))).eval 0 = 1 := by
    rw [Nat.cast_mul (α := ℤ) p,h.leading_left.bound.reindex_pow,map_pow,← mul_pow]
    exact hf.power_top p
  obtain ⟨T,W,hw,hT,hx⟩ := hr.cover htop hm h.edge.pos hL hR
    (pow_ne_zero p ha) (pow_ne_zero q hb) he hN (ht.trans_ne one_ne_zero)
  rw [ht,map_one,one_mul] at hT
  rw [Nat.cast_mul (α := ℤ) p,h.leading_left.bound.reindex_pow,map_pow,← mul_pow] at hw hT
  rw [Nat.cast_mul (α := ℤ) q,h.leading_right.bound.reindex_pow,map_pow,← mul_pow] at hw
  exact ⟨_,_,T,W,J,hf,hw,hT.symm,hx⟩

variable [IsAlgClosed K]

/-- With just one heavy site the order of decay at infinity cannot
exceed the pole order of a nonzero rational moment there. -/
theorem Horizontal.single_ratio (h : Horizontal P Q T r s A B)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B) (hp : 0 < p) (hq : 0 < q)
    (hr : Fraction (P^p) (Q^q) (p*(r*B)) F R) (ha : F ≠ 0) (hn : slice R (p*(r*B)-1) ≠ 0)
    (hk : (F*slice (P^p) (p*(r*B))).rootMultiplicity 0 ≤
      (slice R (p*(r*B)-1)).rootMultiplicity 0+k)
    (hl : 0 < L) (hb : L*B ≤ A) : L ≤ k := by
  obtain ⟨hu,hd,ho⟩ := h.top_orders
  have hm := Nat.mul_pos hp (Nat.mul_pos h.data.left_pos h.pos)
  have h₁ := (h.minimal.horizontal h.left).bound
  have h₂ := h₁.pow p
  rw [← Nat.cast_mul] at h₂
  have ht := h₁.slice_pow p
  have hv := ht.trans_ne (pow_ne_zero p hu)
  have hd' : (slice (P^p) (p*(r*B))).natDegree = p*(r*A) := by rw [ht,natDegree_pow,hd]
  have hi := hr.infinity_ratio hq hp h₂ hm ha hv hn h.minimal.keller (b := 1) (by
    rw [hd',Nat.cast_mul,Nat.cast_mul (α := ℤ) p (r*B),mul_assoc,← mul_add]
    apply Bound.pow
    intro i he
    have hh := degree_mem he
    rw [degree_pair,h.data.left,mul_add] at hh
    rw [wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
    omega) hl (by rw [hd',mul_left_comm L,mul_left_comm L]
                  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))
  have hD := mul_ne_zero ha hv
  have hx : (X:K[X])^k ≠ 0 := pow_ne_zero _ X_ne_zero
  have hu' : F*slice (P^p) (p*(r*B)) ∣ slice R (p*(r*B)-1)*X^k := by
    apply GD.dvd_of_orders hD
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero hn hx)]
    by_cases he : t = 0
    · rw [he,order_pow X_ne_zero,simple_order (f := (X:K[X])) (by simp) (by simp),mul_one]
      exact hk
    obtain ⟨_,hc⟩ := h.clock
    have hh := hc.no_resonance t
    rw [one_mul] at hh
    have hb' := hs t he
    rw [rootMultiplicity_mul hD]
    exact (hr.finite_ratio hq hp h₂ h.minimal.keller hv hn (by
      rw [ht,order_pow hu,ho]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega)
        h.data.left_pos) hp)).trans (Nat.le_add_right _ _)
  have hdv := natDegree_le_of_dvd hu' (mul_ne_zero hn hx)
  rw [natDegree_mul hn hx,natDegree_X_pow] at hdv
  omega

end J2
