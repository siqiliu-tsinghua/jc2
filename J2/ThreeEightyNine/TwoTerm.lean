module

public import J2.ThreeEightyNine.TwoCharts

/-! # Order and first term of an exterior test -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : Plane K} {i j k n : ℕ} {u v b c : K}

/-- A lower bound for the order in x. -/
def Van (i : ℕ) (G : Plane K) := x K^i ∣ G

/-- The coefficient at order i, with a remainder of order at least i+k. -/
def Term (i k : ℕ) (G : Plane K) (u : K) :=
  Van (i+k) (G - MvPolynomial.C u*x K^i)

omit [CharZero K] [IsAlgClosed K]

namespace Van

theorem nil (G : Plane K) : Van 0 G := by simp [Van]

theorem pure (i : ℕ) : Van i (x K^i) := dvd_refl _

theorem low (h : Van i G) (hn : j ≤ i) : Van j G :=
  dvd_trans (pow_dvd_pow _ hn) h

theorem add (h : Van i G) (g : Van i H) : Van i (G+H) := dvd_add h g
theorem sub (h : Van i G) (g : Van i H) : Van i (G-H) := dvd_sub h g
theorem right (h : Van i G) (H : Plane K) : Van i (G*H) := dvd_mul_of_dvd_left h H
theorem left (h : Van i G) (H : Plane K) : Van i (H*G) := dvd_mul_of_dvd_right h H
theorem neg (h : Van i G) : Van i (-G) := dvd_neg.mpr h

theorem mul (h : Van i G) (g : Van j H) : Van (i+j) (G*H) := by
  unfold Van
  rw [pow_add]
  exact mul_dvd_mul h g

theorem pow (h : Van i G) (n : ℕ) : Van (i*n) (G^n) := by
  unfold Van
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd h _

theorem start (h : Van (i+k) G) : Term i k G 0 := by simpa [Term] using h

end Van

namespace Term

theorem rest (h : Term i k G u) : Van (i+k) (G-MvPolynomial.C u*x K^i) := h

theorem order (h : Term i k G u) : Van i G := by
  simpa only [sub_add_cancel] using
    (h.rest.low (Nat.le_add_right i k)).add ((Van.pure i).left (MvPolynomial.C u))

theorem low (h : Term i k G u) (hn : j ≤ k) : Term i j G u :=
  h.rest.low (Nat.add_le_add_left hn i)

theorem zero (h : Term i k G u) (hu : u = 0) : Van (i+k) G := by
  simpa [hu] using h.rest

theorem pure (u : K) (i k : ℕ) : Term i k (MvPolynomial.C u*x K^i) u := by
  simp [Term,Van]

theorem coeff (u : K) (k : ℕ) : Term 0 k (MvPolynomial.C u) u := by
  simpa using pure u 0 k

theorem xpow (i k : ℕ) : Term i k (x K^i) 1 := by simpa using pure (1:K) i k

theorem mul (h : Term i k G u) (g : Term j k H v) : Term (i+j) k (G*H) (u*v) := by
  have ha := (h.rest.mul g.order).add (H:=MvPolynomial.C u*x K^i*(H-MvPolynomial.C v*x K^j))
    (by rw [show i+k+j=i+(j+k) by omega]; exact ((Van.pure i).left _).mul g.rest)
  unfold Term
  rw [show i+j+k=i+k+j by omega,map_mul,pow_add]
  convert ha using 1
  ring

theorem add (h : Term i k G u) (g : Term i k H v) : Term i k (G+H) (u+v) := by
  unfold Term
  rw [map_add]
  convert h.rest.add g.rest using 1
  ring

theorem sub (h : Term i k G u) (g : Term i k H v) : Term i k (G-H) (u-v) := by
  unfold Term
  rw [map_sub]
  convert h.rest.sub g.rest using 1
  ring

theorem diff (h : Term i k G u) (g : Term i k H u) : Van (i+k) (G-H) :=
  (h.sub g).zero (sub_self _)

theorem sq (h : Term i k G u) : Term (i+i) k (G^2) (u^2) := by simpa only [pow_two] using h.mul h

end Term

end J2.ThreeEightyNine.Eights
