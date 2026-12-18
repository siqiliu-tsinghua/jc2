module

public import J2.Split360.Nine.Near

/-! # Leading terms at each end of the horizontal row -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
variable {D' : Plane K} [CharZero K]


def atRoot (P : Plane K) (z : K) (m i k : ℕ) :=
  ((term m 36 P i).comp (X+C z)).coeff k

structure Slope (G U : Plane K) (z e b : K) : Prop where
  nz : e ≠ 0
  angle : Angle U b
  sixth : ∀ i : ℕ, i ≤ 12 → (X-C z)^(i/2) ∣ term 6 36 G i
  odd : ∀ k : ℕ, k ≤ 5 → atRoot G z 6 (2*k+1) k=e*(rowAt 6 U 0).coeff (2*k)
  cube : ∀ i : ℕ, 13 ≤ i → i ≤ 17 → (X-C z)^((i+1)/2) ∣ term 3 36 G i
  polar : atRoot G z 3 14 7 ≠ 0
  ratio : atRoot G z 3 16 8=b^2*atRoot G z 3 14 7

theorem Near.odd_lead (h : Near G D' H U z e b) (hk : k ≤ 5) :
    atRoot G z 6 (2*k+1) k=e*(rowAt 6 U 0).coeff (2*k) := by
  have he := h.six (i:=2*k+1) (by omega) (by omega)
  have hz := X_pow_dvd_iff.mp (h.heavy.order 6 (2*k+1) (k+1) (by omega)) k (by omega)
  rw [atRoot,he.coeff (by omega : k < 6),coeff_add,hz,zero_add,Nat.add_sub_cancel,
    leading_product (h.heavy.order _ _ _ (by omega : 2*k ≤ 2*k+1)),h.a.last,pow_one,
    h.heavy.base]

theorem Near.polar_lead (h : Near G D' H U z e b) (hi : 6 ≤ i) (hn : i ≤ 7) :
    atRoot G z 3 (2*(i+1)) (i+1)=e^2*(term 3 30 H (2*i)).coeff (i+1) := by
  have he := h.cube (i:=2*(i+1)) (by omega) (by omega)
  have hz := h.heavy.cubic_order (i:=2*(i+1)) (k:=i+2) (by omega) (by omega) (by omega)
  have hw := h.heavy.cubic_order (i:=2*(i+1)-1) (k:=i+2) (by omega) (by omega) (by omega)
  rw [atRoot,he.coeff (by omega : i+1 < 9),coeff_add,coeff_add,X_pow_dvd_iff.mp hz _ (by omega),
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hw (term 3 6 D' 1)) _ (by omega),zero_add,zero_add,
    show 2*(i+1)-2=2*i by omega,leading_product
      (h.heavy.cubic_order (i:=2*i) (k:=i+1) (by omega) (by omega) (by omega)),h.c.last]

theorem Near.slope (h : Near G D' H U z e b) : Slope G U z e b := by
  refine ⟨h.nz,h.heavy.angle,?_,fun _ => h.odd_lead,?_,?_,?_⟩
  · intro i hi
    rcases eq_zero_or_pos i with rfl|hn
    · simp
    rw [X_sub_C_pow_dvd_iff]
    apply ((h.six hn (by omega)).lower (by omega : i/2 ≤ 6)).dvd
    exact dvd_add (h.heavy.order _ _ _ (by omega))
      (dvd_mul_of_dvd_right (h.heavy.order _ _ _ (by omega)) _)
  · intro i hi hn
    rw [X_sub_C_pow_dvd_iff]
    apply ((h.cube (by omega) (by omega)).lower (by omega : (i+1)/2 ≤ 9)).dvd
    exact dvd_add (dvd_add (h.heavy.cubic_order (by omega) (by omega) (by omega))
      (dvd_mul_of_dvd_right (h.heavy.cubic_order (by omega) (by omega) (by omega)) _))
      (dvd_mul_of_dvd_right (h.heavy.cubic_order (by omega) (by omega) (by omega)) _)
  · exact (h.polar_lead (i:=6) (by decide) (by decide)) ▸
      mul_ne_zero (pow_ne_zero 2 h.nz) h.heavy.pole.1
  have h₁ : atRoot G z 3 14 7=e^2*(term 3 30 H 12).coeff 7 :=
    h.polar_lead (i:=6) (by decide) (by decide)
  have h₂ : atRoot G z 3 16 8=e^2*(term 3 30 H 14).coeff 8 :=
    h.polar_lead (i:=7) (by decide) (by decide)
  rw [h₁,h₂,h.heavy.pole.2,mul_left_comm]

end J2.Split360.Nine
