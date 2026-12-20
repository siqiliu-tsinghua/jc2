module

public import J2.RatioMoment.Selected

/-! # A single heavy place with earlier shifts on its branch -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R U V H : Plane K} {z : K} {F : K[X]}
    {r s g M A B u v D c k e N n p j i : ℕ}

variable {f : K[X]} {J : K} {a b l L : ℕ}

open scoped Classical
variable {q w d : ℕ}

/-- Read an oriented test at a unique heavy place. The light places are
estimated individually, and earlier integral shifts are allowed. -/
theorem Heavy.read_single (h : Heavy r s D c B k l p q P Q f J z)
    (hp : 0 < p) (hk : 0 < k) (hd : D < c*k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N)
    (hcard : B < k+k) (hsize : i+2*(p*(r*D)) < N) (hle : c*l ≤ D)
    (hw : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b 1 i N = true) :
    ∃ A B T : K[X], ∃ x : K, EndForm r s k b A B x ((b:K)*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧ A^p ∣ X^w*B^q-T := by
  have h₁ : (group f k).card ≤ 1 := by
    by_contra! hn
    have hh := (Nat.mul_le_mul_right k hn).trans_lt h.count
    omega
  have s : Selected r s D c B k p q P Q f J z := by
    refine ⟨h.toFace,h.root,?_,h.window⟩
    intro x hx
    rcases h.masses x with he|he
    · exact (Nat.mul_le_mul_left c he).trans hle
    have hh := Cover.two_orders h.monic.ne_zero hx
    rw [h.root,he,h.degree] at hh
    omega
  have hl : (c:ℤ)*↑(p*r*l:ℕ) ≤ ↑(p*(r*D):ℕ) := by
    have ht' := Nat.mul_le_mul_left (p*r) hle
    rw [← mul_assoc,mul_comm (p*r) c,mul_assoc c,mul_assoc p r D] at ht'
    exact_mod_cast ht'
  exact s.read_of_quiet hp hk hd hs hab ht he hd' hi hN (by omega)
    (quiet_group h.toFace h.window h.masses hp hk hd hs hab ht h₁ hsize hl hw hb)

end J2.RatioMoment
