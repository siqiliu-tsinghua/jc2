module

public import J2.Local.Grid
public import J2.Univariate.RootPower

/-!
# Two constraints after translation to a nonzero root

The first coordinate keeps a congruence of modulus gcd(A,B). Also,
the common divisor of all nonzero root multiplicities divides the
degree left after removing the root at the origin.
-/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {A B k a b : ℕ} {t : ℤ}

theorem Grid.project (h : Grid P A B t) : Grid P 0 (Nat.gcd A B) t := by
  intro m hm
  have h₁ : (Nat.gcd A B:ℤ) ∣ (B:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h₂ : (Nat.gcd A B:ℤ) ∣ (A:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd := dvd_add (h₁.trans (h m hm)) (dvd_mul_of_dvd_left h₂ (m 1:ℤ))
  convert hd using 1
  push_cast
  ring

theorem Grid.other_child (hp : Grid P A B t) (hb : Bound (inward a b) P (-((a:ℤ)*k))) (z : K) :
    Grid (centerFace (inward a b) (-((a:ℤ)*k)) 1 z P) 0
      (Nat.gcd (a+b*A) (b*B)) (b*t-a*(k:ℤ)) := by
  have h := (hp.zero_child hb).project
  rw [centerFace,map_zero,add_zero,subst_id] at h
  simpa [shiftY,centerFace] using h.shift (a := 0) (by simp) z

open Polynomial in
theorem mass_dvd [IsAlgClosed K] {f : Polynomial K} (hf : f ≠ 0)
    (hd : ∀ z : K, z ≠ 0 → k ∣ f.rootMultiplicity z) :
    k ∣ f.natDegree - f.rootMultiplicity 0 := by
  obtain ⟨g,hg,hn⟩ := order_factor hf 0
  have hgn : g ≠ 0 := fun he => hn (by rw [he,Polynomial.eval_zero])
  have hm (z : K) : k ∣ g.rootMultiplicity z := by
    by_cases hz : z = 0
    · rw [hz,rootMultiplicity_eq_zero hn]; exact dvd_zero _
    have hh := hd z hz
    rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hgn),
      rootMultiplicity_eq_zero (by simp [IsRoot,hz]),zero_add] at hh
    exact hh
  obtain ⟨c,p,hc,he⟩ := pow_of_orders hgn hm
  have hh := congrArg natDegree hg
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hgn,natDegree_pow,
    natDegree_X_sub_C,mul_one,he,natDegree_C_mul hc,natDegree_pow] at hh
  rw [hh,Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

open Polynomial in
/-- If the rational exponent m/n is integral on every root order,
then the clock has a single centre. Apply the integral case to f^m. -/
theorem Clock.integral_orders [CharZero K] [IsAlgClosed K] {m n : ℕ}
    {f g : Polynomial K} {c : K} (h : Clock m n f g c) (hf : 0 < f.natDegree)
    (hd : ∀ z : K, n ∣ m*f.rootMultiplicity z) :
    ∃ z, f.rootMultiplicity z = f.natDegree := by
  have ht : Clock 1 n (f^m) g c := by
    refine ⟨by decide,h.den,pow_ne_zero _ h.nz,h.source,?_⟩
    rw [Nat.cast_one,one_mul]
    apply mul_left_cancel₀ h.nz
    linear_combination f^m*h.eqn + g*scaled_derivative_pow f m
  obtain ⟨z,hz⟩ := ht.divisible_orders (by rw [natDegree_pow]; exact Nat.mul_pos h.pos hf)
    (by intro z; rw [order_pow h.nz]; exact hd z)
  rw [order_pow h.nz,natDegree_pow] at hz
  exact ⟨z,Nat.mul_left_cancel h.pos hz⟩

end J2
