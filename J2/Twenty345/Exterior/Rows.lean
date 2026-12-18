module

public import J2.Twenty345.Exterior.Top

/-! # The two exterior coefficients of the third row -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Residue
variable {K : Type*} [Field K] {P Q : Plane K} {o : Bud K}
    {i j k n m : ℕ} {d s : K} {A B : K[X]}

/-- The zeroth and fifteenth rows in the exterior coordinate are divisible
by the twentieth and seventeenth powers of the same quadratic. Each
has degree at most one above the degree of this factor. -/
theorem exterior_rows [CharZero K] (hm : MonicY P 40) (hl : Level (dir 2 3) P 40)
    (ho : Pair (exterior P) o) (hb : o.b = 0) (he : o.e = 0) (hg : o.g = 0) :
    ((coeffX P 3).comp (X+C o.s)).coeff 38 = -20*o.d^2 ∧
    ((coeffX P 3).comp (X+C o.s)).coeff 33 =
      -17*o.d^2*((border P).comp (X+C o.s)).coeff 35 := by
  have ht : MonicY (center o.s P) 40 := ⟨shift_bound hm.bound _,
    (shift_slice hm.bound _).trans hm.top⟩
  have h₀ := Exterior.adjacent (j := 0) (k := 19) (Exterior.degree hl o.s (i := 0) (by decide))
    (Exterior.divisible hl ho hb he hg (by decide)) (by decide)
  have h₁ := Exterior.adjacent (j := 1) (k := 16) (Exterior.degree hl o.s (i := 15) (by decide))
    (Exterior.divisible hl ho hb he hg (by decide)) (by decide)
  rw [Exterior.slot hl o.s (i := 3) (by decide),Exterior.slot hl o.s (i := 0) (by decide),
    coeffX_zero,← border_center,ht.border_top] at h₀
  rw [Exterior.slot hl o.s (i := 3) (by decide),Exterior.slot hl o.s (i := 0) (by decide),
    coeffX_zero] at h₁
  norm_num at h₀ h₁ ⊢
  exact ⟨h₀,h₁⟩

end J2.Twenty345.Reverse
