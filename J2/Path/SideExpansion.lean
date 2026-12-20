module

public import J2.Path.SideOrders
public import J2.Residue.Side
public import J2.Residue.Select

/-! # Horizontal residue at the top of a chain of positive sides -/

@[expose] public section
noncomputable section
namespace J2.PositiveSide
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q H R : Plane K} {a b : K}
    {r s g M B p q u v l D c N e : ℕ} {A : Polynomial K}

omit [CharZero K] in
theorem expansion_orders (h : PositiveSide P Q H r s g M B p q u v l D c)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hr : Fraction P Q (r*B) A R)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : s*D+u = r*D+e) (hN : 0 < N) :
    let U := C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P
    let V := C b*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q
    ∃ T W, Piece U V T W (r*B) N ∧
      (border T).rootMultiplicity 0 = r*q ∧
      (∀ z : K, (border T).rootMultiplicity z = r*(col H).rootMultiplicity z) ∧
      Source U V (r*D) (s*D) c ∧ Expansion (Polynomial.expand K v (slice R (r*B-1)))
        (Polynomial.expand K v (A*slice P (r*B))) (slice W (r*B-1)) e N := by
  let U := C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P
  obtain ⟨α,_,hα,_,h₁,_⟩ := h.powers
  have hu := h.first.bound
  have hv := h.second.bound
  have hf : border U = Polynomial.C (a*α)*(col H)^r := by
    rw [show U = _ from rfl,map_mul,border_C,hu.border_reindex,h₁]
    change _*col _ = _
    rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  have hn := Polynomial.C_ne_zero.mpr (mul_ne_zero ha hα)
  have hx := mul_ne_zero hn (pow_ne_zero r h.col_ne)
  have hd : (border U).natDegree = r*B := by
    rw [hf,Polynomial.natDegree_mul hn (pow_ne_zero _ h.col_ne),Polynomial.natDegree_C,
      Polynomial.natDegree_pow,h.col_degree,zero_add]
  have ht : (slice U (r*B)).eval 0 ≠ 0 := by
    rw [slice_border,← hd,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (hf.trans_ne hx)
  obtain ⟨T,W,hw,hT,hx'⟩ := hr.cover hp (Nat.mul_pos h.degrees.left_pos h.bp) h.vp'
    hu hv ha hb he hN ht
  have ho (z : K) : (border T).rootMultiplicity z = r*(col H).rootMultiplicity z := by
    have hh := congrArg (Polynomial.rootMultiplicity z) (hT.symm.trans hf)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ht)
      hw.monic.border_ne),Polynomial.rootMultiplicity_C,zero_add,
      Polynomial.rootMultiplicity_mul hx,Polynomial.rootMultiplicity_C,zero_add,
      order_pow h.col_ne] at hh
    exact hh
  refine ⟨T,W,hw,by rw [ho,h.col_zero],ho,?_,hx'⟩
  obtain ⟨J,_,hj⟩ := h.minimal.keller
  refine ⟨a*b*(-(v:K)*J),?_⟩
  have he' : (c:ℤ) = u-(v:ℤ) := by rw [h.source,Nat.cast_sub h.slope.le]
  rw [localJac_scale,column_source hu hv hj,he',Int.cast_natCast,← mul_assoc,← map_mul]

omit [CharZero K] in
theorem expansion_bounded {l' : ℕ} (h : PositiveSide P Q H r s g M B p q u v l D c)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hr : Fraction P Q (r*B) A R)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : s*D+u = r*D+e) (hN : 0 < N)
    (hl : ∀ z : K, z ≠ 0 → (col H).rootMultiplicity z ≤ l') :
    let U := C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P
    let V := C b*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q
    ∃ T W, Piece U V T W (r*B) N ∧
      (border T).rootMultiplicity 0 = r*q ∧
      (∀ z : K, z ≠ 0 → (border T).rootMultiplicity z ≤ r*l') ∧
      Source U V (r*D) (s*D) c ∧ Expansion (Polynomial.expand K v (slice R (r*B-1)))
        (Polynomial.expand K v (A*slice P (r*B))) (slice W (r*B-1)) e N := by
  obtain ⟨T,W,hw,h₀,ho,hj,hx⟩ := h.expansion_orders hp hr ha hb he hN
  exact ⟨T,W,hw,h₀,fun z hz => (ho z).trans_le (Nat.mul_le_mul_left _ (hl z hz)),hj,hx⟩

theorem expansion (h : PositiveSide P Q H r s g M B p q u v l D c)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hr : Fraction P Q (r*B) A R)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : s*D+u = r*D+e) (hN : 0 < N) :
    let U := C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P
    let V := C b*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q
    ∃ T W, Piece U V T W (r*B) N ∧
      (border T).rootMultiplicity 0 = r*q ∧
      (∀ z : K, z ≠ 0 → (border T).rootMultiplicity z ≤ r*l) ∧
      Source U V (r*D) (s*D) c ∧ Expansion (Polynomial.expand K v (slice R (r*B-1)))
        (Polynomial.expand K v (A*slice P (r*B))) (slice W (r*B-1)) e N :=
  h.expansion_bounded hp hr ha hb he hN (fun _ => h.col_order_le)

end J2.PositiveSide
