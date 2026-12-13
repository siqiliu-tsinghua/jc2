module

public import J2.TwoHundred.Seven.Determinant
public import J2.TwoHundred.Seven.Unit

/-! # Terminal contradiction for the sevenfold angle at degree 200 -/

@[expose] public section
namespace J2.TwoHundred.Seven
open Check

variable {K : Type*} [Field K] {f g H : Polynomial K}

theorem Reduced.contradiction [CharP K 29] (h : Reduced f g H) : False := by
  have hx : value (Cert.point f) 17 ≠ 0 := by
    rw [value_prime _ (by decide : Nat.Prime 17)]
    change f.coeff 7 ≠ 0
    rw [← h.df,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (Good.ne_zero h.four.f0)
  have hh := (Check.empty _).cons (Cert.read_delta h)
  have hh := hh.cons (Cert.missing h 15 (by decide) (by decide))
  have hh := hh.cons (Cert.missing h 14 (by decide) (by decide))
  have hh := hh.cons (Cert.missing h 13 (by decide) (by decide))
  have hh := hh.cons (Cert.missing h 12 (by decide) (by decide))
  have hh := hh.cons (Cert.missing h 11 (by decide) (by decide))
  have hh := hh.cons (Cert.missing h 10 (by decide) (by decide))
  exact Cert.invalid hx hh

theorem exclude [CharZero K] [IsAlgClosed K] {P Q R : Plane K} {z : K}
    (h : Branch P Q R z 50 3 4 35 15 5 2 5 3 7) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := model h
  obtain ⟨A,hA,_,_,_,hr⟩ := h.reduce
  exact hr.contradiction

end J2.TwoHundred.Seven
