module

public import J2.Local.Corrections
public import J2.Local.Equation
public import J2.Local.Tree
public import J2.Univariate.Orders

/-! # Polynomial corrections below the first relation of two coprime powers -/

@[expose] public section
noncomputable section
namespace J2.Primitive
open MvPolynomial

variable {r s i j : ℕ} {D B : ℤ}

/-- Choose the second exponent by reducing a Bézout solution modulo r. -/
theorem represent (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s)
    (hd : 0 < D) (h : D ∣ B) (hl : (((r:ℤ)-1)*s-r)*D < B) (hu : B ≤ r*(s*D)) :
    ∃ i j : ℕ, B = i*(r*D)+j*(s*D) ∧ (i*(r:ℤ)+j*s < r*s ∨ j = 0) := by
  obtain ⟨n,rfl⟩ := h
  have hr' : 0 < (r:ℤ) := Nat.cast_pos.mpr hr
  have hs' : 0 < (s:ℤ) := Nat.cast_pos.mpr hs
  have hm : ((r:ℤ)-1)*s-r < n := lt_of_mul_lt_mul_right (by rwa [mul_comm n]) hd.le
  have hn : n ≤ (r:ℤ)*s := le_of_mul_le_mul_right (by rw [mul_comm n,mul_assoc]; exact hu) hd
  rcases hn.eq_or_lt with he|ht
  · exact ⟨s,0,by rw [he]; ring,Or.inr rfl⟩
  obtain ⟨p,q,hpq⟩ := hc.isCoprime
  let j := q*n % r
  let i := p*n + s*(q*n/r : ℤ)
  have hj : 0 ≤ j := Int.emod_nonneg _ hr'.ne'
  have hj' : j ≤ r-1 := by
    have := Int.emod_lt_of_pos (q*n) hr'
    unfold j; omega
  have he : n = i*r+j*s := by
    unfold i j
    linear_combination -n*hpq - (s:ℤ)*Int.emod_add_mul_ediv (q*n) r
  have hi : 0 ≤ i := by
    have ha : -(r:ℤ) < i*r := by
      linear_combination hm + he + (s:ℤ)*hj'
    have hb : (-1:ℤ) < i := lt_of_mul_lt_mul_right (by simpa using ha) hr'.le
    omega
  refine ⟨i.toNat,j.toNat,?_,Or.inl ?_⟩ <;> rw [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj]
  · linear_combination D*he
  · rwa [← he]

variable {K : Type*} [Field K] {P Q : Plane K} {a b E F T A L d : ℤ}
  {f g p : Polynomial K}

/-- The correction lowers the bracket at any simultaneous face of
relative levels r d, s d, as long as d is positive. -/
theorem lower (hp : Layer a b E P (r*d) f) (hq : Layer a b F Q (s*d) g)
    (hj : Layer a b (E+F) (localJac E F P Q) L p) (hd : 0 < d)
    (he : B = i*E+j*F) (ht : B ≤ T) (hlt : i*(r:ℤ)+j*s < r*s ∨ j = 0) (v : K) :
    Bound (inward a b)
      (localJac E T P (C v*(x K^(T-B).toNat*(P^i*Q^j))))
      (((r:ℤ)-1)*(s*d)+L-b*(E+T)-1) := by
  rw [localJac_correction he ht]
  by_cases hz : j = 0
  · simp only [hz,Nat.cast_zero,map_zero,zero_mul,mul_zero]
    exact bound_zero _ _
  have h := ((layer_x_pow (K := K) a b (T-B).toNat).top.bound.mul
    ((hp.top.bound.pow i).mul (((hq.top.bound.pow (j-1)).mul hj.top.bound).C_mul (j:K)))).C_mul v
  apply h.mono
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,Int.toNat_of_nonneg (by omega)]
  have hh := mul_lt_mul_of_pos_right (hlt.resolve_right hz) hd
  have hle := Int.add_one_le_of_lt hh
  rw [he]
  linear_combination hle

end J2.Primitive
