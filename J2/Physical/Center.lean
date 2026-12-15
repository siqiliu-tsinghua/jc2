module

public import J2.Physical.Light

/-! # Centered quadratic and cubic coefficients in the physical sextic -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g : Polynomial K} {a b d z J : K} {m n r k i j : ℕ}

section
variable {R : Type*} [CommRing R]
def second (a b c : R) := 12*(a*c)-5*(b*b)

def third (a b c e : R) := 27*(a*a*e)-18*(a*b*c)+5*(b*b*b)
end

theorem pair_second (T : ℕ → Plane K) :
    y K^2*second (T 0) (T 1) (T 2) = second (moment 6 6 T) (moment 6 5 T) (moment 6 4 T) := by
  norm_num [moment,second,Finset.sum_range_succ,Nat.choose]
  ring

theorem pair_third (T : ℕ → Plane K) :
    y K^3*third (T 0) (T 1) (T 2) (T 3) =
      third (moment 6 6 T) (moment 6 5 T) (moment 6 4 T) (moment 6 3 T) := by
  norm_num [moment,third,Finset.sum_range_succ,Nat.choose]
  ring

theorem lift_numeral {N : ℕ} [N.AtLeastTwo] (m : ℕ) (d : K) (p : K[X]) :
    lift m d (OfNat.ofNat N*p) = OfNat.ofNat N*lift m d p := by
  exact_mod_cast lift_nat m d p N

theorem second_degree {a b c : K[X]} (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) :
    (second a b c).natDegree ≤ m+m := by
  apply (natDegree_sub_le ..).trans
  rw [← map_ofNat C,← map_ofNat C]
  exact max_le ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add ha hc)))
    ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add hb hb)))

theorem third_degree {a b c e : K[X]} (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) (he : e.natDegree ≤ m) :
    (third a b c e).natDegree ≤ m+m+m := by
  apply (natDegree_add_le ..).trans
  refine max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_ <;>
    rw [← map_ofNat C] <;> apply (natDegree_C_mul_le ..).trans <;> apply natDegree_mul_le.trans
  · exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha ha)) he
  · exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc
  · exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add hb hb)) hb

theorem lift_second {a b c : K[X]} (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) :
    lift (m+m) d (second a b c) = second (lift m d a) (lift m d b) (lift m d c) := by
  rw [second,lift_sub,lift_numeral,lift_numeral,lift_mul d ha hc,lift_mul d hb hb]
  rfl

theorem lift_third {a b c e : K[X]} (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) (he : e.natDegree ≤ m) :
    lift (m+m+m) d (third a b c e) =
      third (lift m d a) (lift m d b) (lift m d c) (lift m d e) := by
  rw [third,lift_add,lift_sub,lift_numeral,lift_numeral,lift_numeral,
    lift_mul d (natDegree_mul_le.trans (Nat.add_le_add ha ha)) he,
    lift_mul d (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc,
    lift_mul d (natDegree_mul_le.trans (Nat.add_le_add hb hb)) hb,
    lift_mul d ha ha,lift_mul d ha hb,lift_mul d hb hb]
  rfl

namespace Frame

variable [CharZero K] (h : Frame 24 6 d P) (hl : Light P U 24)
include h hl

theorem quadratic :
    let p := coeffX (chart 24 6 d P)
    (second (p 0) (p 1) (p 2)).natDegree ≤ 40 := by
  apply lift_degree (k := 8) (d := d) hl.unit
    (second_degree (h.degrees 0) (h.degrees 1) (h.degrees 2)) (by decide)
  apply x_pow_cancel (P := subst (x K) U (y K^2))
    (by rw [map_pow,subst_y,map_pow]; exact pow_ne_zero _ fun e => hl.unit (by simp [e]))
  rw [← map_mul,lift_second (h.degrees 0) (h.degrees 1) (h.degrees 2)]
  change x K^8 ∣ subst (x K) U (y K^2*second (strip 24 6 d P 0) (strip 24 6 d P 1)
    (strip 24 6 d P 2))
  rw [pair_second,second]
  simp only [map_sub,map_mul,map_ofNat]
  have h₁ : x K^4 ∣ _ := h.orders hl (k := 5) (by decide)
  have h₂ : x K^8 ∣ _ := h.orders hl (k := 4) (by decide)
  apply dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₂ _) _)
  apply dvd_mul_of_dvd_right
  exact (pow_add (x K) 4 4).symm ▸ mul_dvd_mul h₁ h₁

theorem cubic :
    let p := coeffX (chart 24 6 d P)
    (third (p 0) (p 1) (p 2) (p 3)).natDegree ≤ 60 := by
  apply lift_degree (k := 12) (d := d) hl.unit
    (third_degree (h.degrees 0) (h.degrees 1) (h.degrees 2) (h.degrees 3)) (by decide)
  apply x_pow_cancel (P := subst (x K) U (y K^3))
    (by rw [map_pow,subst_y,map_pow]; exact pow_ne_zero _ fun e => hl.unit (by simp [e]))
  rw [← map_mul,lift_third (h.degrees 0) (h.degrees 1) (h.degrees 2) (h.degrees 3)]
  change x K^12 ∣ subst (x K) U (y K^3*third (strip 24 6 d P 0) (strip 24 6 d P 1)
    (strip 24 6 d P 2) (strip 24 6 d P 3))
  rw [pair_third,third]
  simp only [map_sub,map_add,map_mul,map_ofNat]
  have h₁ : x K^4 ∣ _ := h.orders hl (k := 5) (by decide)
  have h₂ : x K^8 ∣ _ := h.orders hl (k := 4) (by decide)
  have h₃ : x K^12 ∣ _ := h.orders hl (k := 3) (by decide)
  refine dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₃ _) _)
    (dvd_mul_of_dvd_right ?_ _)) (dvd_mul_of_dvd_right ?_ _)
  · rw [show 12 = 4+8 by decide,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) h₂
  rw [show 12 = 4+4+4 by decide,pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul h₁ h₁) h₁

end Frame

end J2.Physical
