module

public import J2.Pivot.Resultant
public import J2.Pivot.Ends

/-! # A two-end comparison for the product of the other derivative at critical points -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {E D : ℤ} {J : K} {m n i j a b c : ℕ}

namespace Point

variable (h : Point K L)

def cross (u : L) (P Q : Plane K) := h.weight (h.crit u P).roots (h.crit u Q)

theorem jac_weight (he : localJac E D P Q = MvPolynomial.C J*x K^n) (hj : J ≠ 0)
    {u : L} (s : Multiset L) (hs : s ≤ (h.crit u P).roots) :
    h.weight s (fiber h.ι u (radial E P)) * h.weight s (h.crit u Q) =
      h.ν u ^ (n*s.card) := by
  rw [weight,weight,← Multiset.prod_map_mul]
  have hv : ∀ z ∈ s, h.ν ((fiber h.ι u (radial E P)).eval z) *
      h.ν ((h.crit u Q).eval z) = h.ν u^n := by
    intro z hz
    rw [← map_mul,h.on_root he (Multiset.mem_of_le hs hz),map_mul,h.constant hj,
      one_mul,map_pow]
  rw [Multiset.map_congr rfl (g := fun _ => h.ν u^n) hv,Multiset.map_const',
    Multiset.prod_replicate,pow_mul]

variable [CharZero K] [IsAlgClosed L]

theorem jac_product (hp : MonicY P (m+1))
    (he : localJac E D P Q = MvPolynomial.C J*x K^n) (hj : J ≠ 0) (u : L) :
    h.ν ((norm P (radial E P) m).eval₂ h.ι u) * h.cross u P Q =
      h.ν u ^ (n*m) := by
  rw [h.norm_value hp,charge,cross,h.jac_weight he hj _ le_rfl,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(h.top hp _).1]

omit [CharZero K] [IsAlgClosed L] in
theorem endpoints {f : Polynomial K} (hf : f ≠ 0) (hi : 0 < i) (hj : 0 < j) :
    1 ≤ h.ν (f.eval₂ h.ι (h.e^i))^j * h.ν (f.eval₂ h.ι (h.e^j)⁻¹)^i := by
  rw [h.incoming hi hf,← pow_mul]
  have hn := pow_le_pow_of_le_one h.rp.le h.small.le
    (show i*f.natTrailingDegree*j ≤ j*f.natDegree*i from
      calc
        _ ≤ i*f.natDegree*j := by gcongr; exact f.natTrailingDegree_le_natDegree
        _ = _ := by ring)
  refine le_trans ?_ (mul_le_mul_left hn _)
  rw [pow_mul h.r (j*f.natDegree),mul_comm,← mul_pow,h.outgoing hj hf,one_pow]

/-- Products on the two ends cannot both exceed the monomial value.
All exponents in the bounds are natural numbers. -/
theorem cross_bound (hp : MonicY P (m+1))
    (he : localJac E D P Q = MvPolynomial.C J*x K^n) (hj : J ≠ 0)
    (hi : 0 < i) (hj' : 0 < j) (hu : h.r^a ≤ h.cross (h.e^i) P Q)
    (hv : h.r^b ≤ h.cross (h.e^j)⁻¹ P Q*h.r^c) :
    c*i ≤ a*j+b*i := by
  let f := norm P (radial E P) m
  let A := h.ν (f.eval₂ h.ι (h.e^i))
  let B := h.ν (f.eval₂ h.ι (h.e^j)⁻¹)
  have hf : f ≠ 0 := by
    intro hz
    have hn := h.charge_ne he hj (pow_ne_zero i h.en)
    rw [← h.norm_value hp,show norm P (radial E P) m = 0 from hz,eval₂_zero,map_zero] at hn
    contradiction
  have hz : 1 ≤ A^j * B^i := h.endpoints hf hi hj'
  have h₁ : A * h.r^a ≤ h.r^(i*(n*m)) := by
    refine (mul_le_mul_right hu A).trans_eq ?_
    rw [show A = _ from rfl,h.jac_product hp he hj,map_pow,pow_mul h.r i]
  have h₂ : B * h.r^b ≤ (h.r^(j*(n*m)))⁻¹*h.r^c := by
    refine (mul_le_mul_right hv B).trans_eq ?_
    rw [← mul_assoc,show B = _ from rfl,h.jac_product hp he hj,map_inv₀,map_pow,
      inv_pow,pow_mul h.r j]
  have hx := mul_le_mul' (pow_le_pow_left₀ zero_le h₁ j) (pow_le_pow_left₀ zero_le h₂ i)
  rw [mul_pow,mul_pow,mul_pow,inv_pow,← pow_mul h.r (i*(n*m)),
    ← pow_mul h.r (j*(n*m)),show i*(n*m)*j = j*(n*m)*i by ring,
    ← mul_assoc (h.r^(j*(n*m)*i)) _ _,mul_inv_cancel₀ (pow_ne_zero _ h.rp.ne'),one_mul,mul_mul_mul_comm] at hx
  apply (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp
  rw [pow_add,pow_mul,pow_mul,pow_mul]
  exact (le_mul_of_one_le_left zero_le hz).trans hx

end Point

end J2.Pivot
