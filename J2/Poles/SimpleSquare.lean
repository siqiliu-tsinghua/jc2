module

public import J2.ThreeCycle.Amplitude

/-! # The quadratic amplitude law for an arbitrary half-integral simple point -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
    {z J α β v : K} {A B R f : Polynomial K} {D c i d N : ℕ}

/-- Extract the ordinary relation from the simultaneous first and cubic
remainders. No vanishing of the cubic remainder is assumed. -/
theorem ThreeCycle.ordinary (ha : A.natDegree = 2) (hb : B.natDegree = 3)
    (h₁ : A.coeff 1 = 0) (h₀ : B.coeff 0 = 0) (h₂ : B.coeff 2 = 0)
    (he : 2*A*derivative B-3*derivative A*B = C (2*J))
    (hd : R.degree < 2) (hv : R.coeff 1 = v*A.coeff 2) (hr : A ∣ B-R) :
    6*A.coeff 2^3*v^2 = J*B.coeff 3 := by
  have hn : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have ht : A.coeff 2 ≠ 0 := by rw [← ha,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  have hs := degree_mod_lt (B^3) hn
  rw [degree_eq_natDegree hn,ha] at hs
  exact (simple ha hb h₁ h₀ h₂ he hd hv hr (by simpa using hs)
    (div_mul_cancel₀ ((B^3%A).coeff 1) ht).symm
    ⟨B^3/A,by linear_combination -(EuclideanDomain.mod_add_div (B^3) A)⟩).1

variable [IsAlgClosed K]

theorem Chart.simple_square (h : Chart (center z P) (center z Q) 2 3 D c 1)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^3)
    (hj : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q = MvPolynomial.C J*x K^((2+3)*D-c))
    (hz : f.rootMultiplicity z = 1)
    (hs : Sieve.children 2 3 D c 1 (Sieve.survives 2 3 1) = false)
    (hc : i.Coprime 2) (he : 2*((2+3)*D-c) = i*4) (hd : 2*D = i+d)
    (hn : 0 < d) (ht : i*2+(i*3+1) ≤ 2*N) (hv : Value (center z P) (center z Q) 2 N i v) :
    6*α^3*v^2*(eval z (derivative f))^3 = J/d*β := by
  obtain ⟨U,V,path,h',t⟩ := h.forced hs hc he
  have hj' : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((2+3)*D-c) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have h₀ := t.end_eqn (D := D) (d := d) (path.keep hj') (by omega) hn (by omega)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hR,hv',hr⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second (by omega) ht ha
  have hh := ThreeCycle.ordinary (A := initialCol U i 2 (2*1)) (B := initialCol V i 2 (3*1))
    (J := J/d) ha hb (t.first.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (t.second.initial_gap t.coprime (by decide) (by decide))
    (by simpa only [Nat.cast_ofNat,← mul_div_assoc] using h₀) hR hv' hr
  obtain ⟨ha',hu⟩ := TwoHundred.simple_top hp hz
  have hb' := (TwoHundred.simple_top hq hz).1
  change 6*(initialCol U i 2 (2*1)).coeff (2*1)^3*v^2 =
    J/d*(initialCol V i 2 (3*1)).coeff (3*1) at hh
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 hu)
  linear_combination hh

end J2
