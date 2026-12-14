module

public import J2.Twin.Delay
public import J2.Residue.Amplitude

/-! # Specializing a polynomial weight at a terminal residue -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q G : Plane K} {A B T : Polynomial K}
    {z v w : K} {a b i m r s D c k N : ℕ}

theorem Residue.Amplitude.of_lead (hd : A.natDegree = m) (hm : 0 < m)
    (ht : T.degree < m) (hv : T.coeff (m-1) = v*A.coeff m) (he : A ∣ B-T) :
    Amplitude A B v := by
  refine ⟨T,?_,?_,he⟩
  · rw [hd]
    by_cases hz : T = 0
    · rwa [hz,natDegree_zero]
    exact (natDegree_lt_iff_degree_lt hz).mpr ht
  rw [← hd,coeff_natDegree] at hv
  exact hv

/-- At the first possible index a polynomial multiplier is read at the unshifted
root, even if arbitrarily many polynomial translations precede the final slope. -/
theorem Chart.weight_value [CharZero K] [IsAlgClosed K]
    (h : Chart (center z P) (center z Q) r s D c k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) = a*(s*k)) (ht : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hv : Value (center z P) (center z Q) (r*k) N i v)
    (hw : Value (center z P) (center z (G*Q)) (r*k) N i w) :
    w = (border G).eval z * v := by
  obtain ⟨U,V,path,h',t⟩ := h.forced hs hc he
  have hm := Nat.mul_pos h.rp h.kp
  have hd := h'.first.column_degree t.ap t.bp t.first
  obtain ⟨R,hr,hr',hr''⟩ := (hv.shifts hm path).leading hm t.ap t.bp t.first t.second hi ht hd
  obtain ⟨α,T,g⟩ := path.carry
  obtain ⟨S,hS,hS',hS''⟩ := g.leading hw hm t.ap t.bp t.first t.second (d := 0)
    (by rw [pow_zero,one_mul]) (by rwa [add_zero]) ht hd
  rw [Twin.border_test t.ap t.bp] at hS''
  exact (Amplitude.of_lead hd hm hS hS' hS'').unique
    ((Amplitude.of_lead hd hm hr hr' hr'').scale _)

end J2
