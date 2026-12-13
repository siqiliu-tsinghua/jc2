module

public import J2.Cluster.Orders

/-! # The two endpoints give a congruence on the entire orbit mass -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {a b r s k A B j : ℕ} {t τ : ℤ}

theorem distance (hp : Grid P A B t) (hc : a.Coprime b) (hb : 0 < b)
    (hr : 0 < r) {α : K} (hα : α ≠ 0)
    (he : front P (r*k) a b = C α*H^r) (hn : col H ≠ 0) (hd : (col H).natDegree = k)
    (ht : k = (col H).rootMultiplicity 0 + b*j) (hl : (col H).rootMultiplicity 0 < k) :
    B ∣ r*((a+b*A)*j) := by
  let f := col (front P (r*k) a b)
  have hf : f = Polynomial.C α * (col H)^r := by unfold f; rw [he,map_mul,col_C,map_pow]
  have hn' : f ≠ 0 := hf ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero r hn)
  have h₁ : f.natTrailingDegree = r*(col H).rootMultiplicity 0 := by
    rw [← row_order_zero, hf,Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero r hn)),
      Polynomial.rootMultiplicity_C,zero_add,order_pow hn]
  have h₂ : f.natDegree = r*k := by
    rw [hf,Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,hd]
  have hlt : f.natTrailingDegree < f.natDegree := by
    rw [h₁,h₂]; exact Nat.mul_lt_mul_of_pos_left hl hr
  obtain ⟨q,_,hh,hq⟩ := hp.gap hc hb
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn')
    (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hn') hlt
  change f.natDegree - f.natTrailingDegree = _ at hh
  rw [h₁,h₂,ht,mul_add,Nat.add_sub_cancel_left,mul_left_comm r b] at hh
  rw [mul_left_comm, Nat.mul_left_cancel hb hh]
  exact hq

theorem mass (hp : Grid P A B t) (hq : Grid Q A B τ)
    (hc : a.Coprime b) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (hH : Split P Q H r s k a b)
    (ht : k = (col H).rootMultiplicity 0 + b*j) (hl : (col H).rootMultiplicity 0 < k) :
    B ∣ (a+b*A)*j := by
  obtain ⟨_,_,hα,hβ,hP,hQ⟩ := hH.powers
  have h := Nat.dvd_gcd
    (distance hp hc hb hr hα hP (hH.col_ne hb) (hH.degree hb) ht hl)
    (distance hq hc hb hs hβ hQ (hH.col_ne hb) (hH.degree hb) ht hl)
  rwa [Nat.gcd_mul_right,hrs.gcd_eq_one,one_mul] at h

end J2.Cluster
