module

public import J2.Poles.SevenMoments

/-! # The first cubic-root moment excludes all regular sevenfold columns of height above nine -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open MvPolynomial Residue

open OneSixtyFive.Seven Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R A B : Plane K}
    {f W : Polynomial K} {J : K} {m n γ p : ℕ}

omit [IsAlgClosed K] in
theorem seven_order (hp : Box P 9 (3*m)) (hq : Box Q 15 (5*m))
    (he : localJac 9 15 P Q = C J*x K^22) :
    Order (Moment.turn 15 (5*m) Q) (Moment.turn 9 (3*m) P) (5*m) (3*m) 1 := by
  refine ⟨-(C (-J)*y K),?_⟩
  have hh := hp.turn_eqn hq he (j := 1) (by decide)
  rw [add_comm (↑(5*m:ℕ):ℤ) (↑(3*m:ℕ):ℤ)]
  unfold localJac at hh ⊢
  rw [pow_one] at hh
  linear_combination -hh

theorem seven_regular (h : Data 3 5 3 2 m γ P Q R f J) (hγ : 0 < γ)
    (hm : 9 < m) (hz : f.rootMultiplicity 0 = 7)
    (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1)
    (hu : Bound (axis 0) P 9) : False := by
  obtain ⟨_,A,B,t,hn⟩ := h.seven_moments hγ (by omega) hz hs
  obtain ⟨guide,order⟩ := h.outer_orders (by decide) (by decide) (by omega) (z := 0)
    (by omega) (by omega)
  have hv : Bound (axis 0) Q 15 := guide.right (by decide) (by decide)
    order.vertex (by omega) hu h.table.monic.bound
  have hp : Box P 9 (3*m) := ⟨hu,h.table.monic.bound⟩
  have hq : Box Q 15 (5*m) := ⟨hv,h.table.second.axis_of_level (by exact_mod_cast hγ)⟩
  have hj := seven_order hp hq h.equation
  have ho : (slice Q (5*m)).eval 0 = 1 := by
    rw [slice_border,h.second,← (show (f^5).natDegree = 5*m by rw [Polynomial.natDegree_pow,h.degree])]
    exact (h.monic.pow 5).coeff_natDegree
  have hd := t.divA
  rw [pow_two] at hd
  have he := Moment.read hq (hp.mul hp) t.boxA (by decide) rfl (by omega) hd
  rw [hp.turn_mul hp,← pow_two] at he
  have hl := he.1.zero_unit (i := m+3) (by decide) (hq.turn_top ho) (hj.power 2)
    (by omega) (by push_cast; omega)
  rw [slice_coeff,t.boxA.read (show 4+1 = 5 from rfl) (show 3+(m+3) = m+6 by omega)] at hl
  exact hn hl

theorem seven_wide (h : Data 3 5 3 2 m γ P Q R f J) (hγ : 0 < γ)
    (hp : 4 ≤ p) (hm : m = p*3+3) (hz : f.rootMultiplicity 0 = 7)
    (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) : False := by
  have hp' : Principal 3 5 3 2 m 7 0 P Q f (slice R (3*m-1)) J :=
    ⟨h.monic,h.degree,hz,h.clock,h.first,h.second,h.jn,h.equation,by decide,
      by omega,h.table.poly,by rw [h.table.monic.top]; simp,
      h.table.second.axis_of_level (by exact_mod_cast hγ)⟩
  have hn := (hp'.seven_moments hs).1
  rw [slice_coeff] at hn
  obtain ⟨_,_,_,g,hu,_⟩ := h.bounds_of_residue hγ (by decide) (by decide) hp hm
    (z := 0) (by omega) (by omega) hn
  exact seven_regular g hγ (by omega) hz hs hu

end J2.Poles.Data
