module

public import J2.Poles.Forced
public import J2.Poles.Leading
public import J2.HundredEight.FourTerminal

/-!
# A terminal angle with all scalar factors retained

The initial polynomials remember their common amplitude. This is needed
when comparing contributions from different roots of the same column.
-/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {A B : Polynomial K}
  {D c k a b r s d m n N i : ℕ} {z J u v : K} {f g : Polynomial K}

structure EndForm (r s k b : ℕ) (A B : Polynomial K) (u L : K) : Prop where
  da : A.natDegree = r*k
  db : B.natDegree = s*k
  leadA : A.coeff (r*k) = u^r
  leadB : B.coeff (s*k) = u^s
  first : ∀ j ≤ r*k, ¬ b ∣ r*k-j → A.coeff j = 0
  second : ∀ j ≤ s*k, ¬ b ∣ s*k-j → B.coeff j = 0
  eqn : r*A*derivative B-s*derivative A*B = C L

theorem Bound.initial_gap (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hc : a.Coprime b) (hj : i ≤ m) (hn : ¬ b ∣ m-i) :
    (initialCol P a b m).coeff i = 0 := by
  apply hp.column_gap
  rw [← Nat.cast_sub hj,← Nat.cast_mul,Int.natCast_dvd_natCast]
  exact fun h => hn (hc.symm.dvd_of_dvd_mul_left h)

variable [CharZero K]

theorem Tie.end_eqn (t : Tie P Q r s k a b)
    (hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = MvPolynomial.C J*x K^n)
    (hd : b*D = a*k+d) (hn : 0 < d) (he : b*n+a = a*(r*k+s*k)) :
    let A := initialCol P a b (r*k)
    let B := initialCol Q a b (s*k)
    r*A*derivative B-s*derivative A*B = C ((b:K)*J/d) := by
  have hx := congrArg border (inward_source t.first t.second hj)
  have h₁ : (b:ℤ)*↑(r*D:ℕ) + -((a:ℤ)*↑(r*k:ℕ)) = d*(r:ℤ) := by
    have hh : (b:ℤ)*D = (a:ℤ)*k + d := by exact_mod_cast hd
    push_cast
    linear_combination (r:ℤ)*hh
  have h₂ : (b:ℤ)*↑(s*D:ℕ) + -((a:ℤ)*↑(s*k:ℕ)) = d*(s:ℤ) := by
    have hh : (b:ℤ)*D = (a:ℤ)*k + d := by exact_mod_cast hd
    push_cast
    linear_combination (s:ℤ)*hh
  have h₀ : -((a:ℤ)*↑(r*k:ℕ)) + -((a:ℤ)*↑(s*k:ℕ)) + a + (b:ℤ)*n = 0 := by
    have hh : (b:ℤ)*n+a = (a:ℤ)*(↑(r*k:ℕ)+↑(s*k:ℕ)) := by exact_mod_cast he
    linear_combination hh
  rw [border_localJac,h₀,h₁,h₂,Int.toNat_zero,pow_zero,mul_one,border_C] at hx
  push_cast at hx
  unfold initialCol
  push_cast
  have hd' : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply mul_left_cancel₀ (C_ne_zero.mpr hd')
  rw [← map_mul,mul_div_cancel₀ _ hd',map_natCast]
  linear_combination hx

theorem Tie.endForm (t : Tie U V r s k a b) (h : Chart U V r s D c k)
    (path : Shifts r s c k (center z P) (center z Q) U V)
    (hp : border P = f^r) (hq : border Q = f^s)
    (hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^n) (hf : f = (X-C z)^k*g)
    (hd : b*D = a*k+d) (hn : 0 < d) (he : b*n+a = a*(r*k+s*k)) :
    EndForm r s k b (initialCol U a b (r*k)) (initialCol V a b (s*k)) (g.eval z) ((b:K)*J/d) :=
  ⟨h.first.column_degree t.ap t.bp t.first,h.second.column_degree t.ap t.bp t.second,
    (t.first.initial_top t.bp).trans (by rw [path.border_eq.1,centered_top hp hf]),
    (t.second.initial_top t.bp).trans (by rw [path.border_eq.2,centered_top hq hf]),
    fun _ => t.first.initial_gap t.coprime,fun _ => t.second.initial_gap t.coprime,
    t.end_eqn (path.keep hj) hd hn he⟩

end J2
