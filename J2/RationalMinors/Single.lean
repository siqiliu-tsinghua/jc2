module

public import J2.RationalMinors.Profile
public import J2.RationalMinors.Shift
public import J2.Residue.SingleSeries

/-! # The single-pole estimate for powers in both orders -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q U V : Plane K}
  {u N e m n w t j i : ℕ}

/-- In either order of a Keller pair, powers have only one possible
finite pole. The estimate at infinity bounds each coefficient separately. -/
theorem Profile.single (h : Profile P U m w u t) (v : Profile Q V n i u j)
    (hj : Powered P Q) (he : j+u = t+e) (hN : 0 < N) :
    ∃ B R, Piece U V B R m N ∧ border B = border U ∧
      ∀ l < N, e < u+l → entry R l (m-1) = 0 := by
  obtain ⟨A,M,hA,hh⟩ := rows (Q := Q) h.height h.pos h.ne 0
  have hd := mul_ne_zero hA h.ne
  obtain ⟨R,hr,hs⟩ := hh 0 (by decide)
  rw [pow_zero,one_mul] at hr
  have hp : Top (axis 1) P m := by
    refine ⟨h.height,?_⟩
    intro hz
    exact h.ne (by rw [slice,stripe,hz,map_zero])
  have hmix : J2.mixed (↑u) 1 = dir (-1) u := by funext i; fin_cases i <;> simp
  obtain ⟨B,W,hw,hb,hx⟩ := hr.cover hp h.pos (v := 1) (by decide) (u := u) (E := t) (F := j)
    (by rw [Nat.cast_one,hmix]; exact h.side) (by rw [Nat.cast_one,hmix]; exact v.side)
    (a := (1:K)) one_ne_zero (b := (1:K)) one_ne_zero he hN
    (by simp only [Nat.cast_one,hmix,map_one,one_mul,← h.coord,h.unit]; exact one_ne_zero)
  simp only [Nat.cast_one,hmix,map_one,one_mul,← h.coord,← v.coord,h.unit] at hw hb
  refine ⟨_,_,hw,hb.symm,?_⟩
  let d := (A*slice P m).rootMultiplicity 0
  have hdiv : A*slice P m ∣ slice R (m-1)*X^d := by
    by_cases hn : slice R (m-1) = 0
    · rw [hn,zero_mul]; exact dvd_zero _
    apply GD.dvd_of_orders hd
    intro z
    rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero))]
    by_cases hz : z = 0
    · rw [hz,order_pow X_ne_zero,simple_order (f := (X:K[X])) (by simp) (by simp),mul_one]
      exact Nat.le_add_left _ _
    have hl := h.light z hz
    have ho := hh.finite_powered hj h.height hd (h := 1) (by decide) (by rwa [one,← hs]) hl
    rw [one,← hs,one_mul,one_mul,one_mul] at ho
    apply le_trans _ (Nat.le_add_right _ _)
    by_contra! hg
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at this
    omega
  intro l hl he'
  rw [← slice_coeff]
  apply hx.vanish hd hdiv (by decide) hl (w := u) _ (by simpa)
  intro hn
  have ht := hh.infinity_powered hj h.height h.pos hd (h := 1) (by decide)
    (by rwa [one,← hs]) h.degree h.up h.total (by simp)
  simpa only [one,← hs,mul_one,one_mul] using ht

end J2.RationalMinors
