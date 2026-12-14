module

public import J2.SevenOrbit.Negative

/-! # The two orders contradict the resultant inequality by 48 -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K L : Type*} [Field K] [Field L] {P Q H R U V : Plane K} {z J w α β : K} {f : Polynomial K}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {S : Finset K}

omit [IsAlgClosed K] in
theorem compare {a b c i j m n : ℕ} {E D : ℤ} (h : Point K L)
    (hp : MonicY P (m+1)) (he : localJac E D P Q = MvPolynomial.C J*x K^n) (hj : J ≠ 0)
    (hi : 0 < i) (hj' : 0 < j) (hu : h.AtMost a (h.cross (h.e^i) P Q))
    (hv : h.AtMost b (h.cross h.e U V))
    (hw : h.cross (h.e^j)⁻¹ P Q*h.r^c = h.cross h.e U V) : c*i ≤ a*j+b*i := by
  rw [Point.AtMost] at hu hv
  rw [← hw] at hv
  exact h.cross_bound hp he hj hi hj' hu hv

set_option maxRecDepth 4096 in
theorem Model.impossible (g : Model P Q f z w J) : False := by
  obtain ⟨L,_,_,⟨h⟩⟩ := Pivot.over K
  have hd : (h.line 1 (retreat 1 2 64 P)).natDegree = 63 :=
    (h.top (m := 63) g.unitBack _).1
  have hv := reverse_cross (a := 1) (b := 2) (m := 64) (n := 96) (i := 63) (j := 95)
    h g.backP g.backQ rfl rfl hd
  have hh := compare (i := 8) (j := 2) (m := 63) (c := 95*63) h g.unit g.equation g.jn
    (by decide) (by decide) (g.positive h) (g.negative h) hv
  exact (by decide : ¬ 95*63*8 ≤ 11816*2+3025*8) hh

end J2.SevenOrbit
