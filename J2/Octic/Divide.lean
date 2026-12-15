module

public import J2.Octic.Lift
public import J2.Coefficients.Cone
public import J2.TwoTwentyFour.Seventh.Center

/-! # Dividing the first remainder in powers of the lifted quadratic -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q S : Plane K} {z : K}
  {a b c d e l s w : Polynomial K}

open TwoTwentyFour.Seventh (quad)

def tail (S : Plane K) (a b c d e : Polynomial K) :=
  along a * S^2 + (along b + along d*y K)*S + along c + along e*y K

structure Division (P S : Plane K) (a b c d e : Polynomial K) : Prop where
  eq : P = S^4 + x K^7 * tail S a b c d e
  da : a.natDegree ≤ 1
  db : b.natDegree ≤ 5
  dc : c.natDegree ≤ 9
  dd : d.natDegree ≤ 3
  de : e.natDegree ≤ 7

theorem quadratic (hs : Bound (dir 1 2) S 4) (he : border S = X*(X-C z)) :
    MonicY S 2 ∧ ∃ l s : Polynomial K, S = y K^2 + along l * y K + along s ∧
      l.eval 0 = -z ∧ s.eval 0 = 0 := by
  have ht : Bound (dir 1 2) S (↑(2:ℕ)*2) := hs
  have h₂ : slice S 2 = 1 := by
    rw [ht.slice_corner,he]
    simp [mul_sub,← sq]
  refine ⟨⟨?_,h₂⟩,slice S 1,slice S 0,?_,?_,?_⟩
  · intro m hm
    have := hs m hm
    rw [wt_dir] at this
    rw [wt_axis]
    omega
  · conv_lhs => rw [quad (hs.mono (by decide))]
    rw [h₂,map_one,one_mul]
  · rw [← coeff_zero_eq_eval_zero,slice_coeff,entry,← border_coeff,he]
    simp [mul_sub,← sq]
  · rw [← coeff_zero_eq_eval_zero,slice_coeff,entry,← border_coeff,he]
    simp

theorem divide (hp : Bound (dir 1 2) P 16) (hs : Bound (dir 1 2) S 4)
    (hm : MonicY S 2) (hd : x K^7 ∣ P-S^4) :
    ∃ a b c d e, Division P S a b c d e := by
  obtain ⟨T,hT⟩ := hd
  have ht : Bound (dir 1 2) T 9 := by
    have hh : Bound (dir 1 2) (P-S^4) 16 := hp.sub (hs.pow 4)
    rw [hT] at hh
    exact hh.unpad_dir
  have ht₄ : Bound (axis 1) T 4 := by
    intro m h
    have := ht m h
    rw [wt_dir] at this
    rw [wt_axis]
    omega
  let a := slice T 4
  let U := T - S^2*along a
  have ha : a.natDegree ≤ 1 := ht.slice_degree (by decide)
  have hu : Bound (dir 1 2) U 9 := ht.sub ((hs.pow 2).mul (along_degree ha 2))
  have hu₃ : Bound (axis 1) U 3 := by
    simpa [U,a] using (hm.pow 2).cancel ht₄ (by decide)
  let d := slice U 3
  let V := U - S*(along d*y K)
  have hd : d.natDegree ≤ 3 := hu.slice_degree (by decide)
  have hv : Bound (dir 1 2) V 9 := hu.sub (hs.mul ((along_degree hd 2).mul (bound_y _ _)))
  have hv₂ : Bound (axis 1) V 2 := by
    simpa [V,d] using hm.cancel hu₃ (by decide)
  let b := slice V 2
  let W := V-S*along b
  have hb : b.natDegree ≤ 5 := hv.slice_degree (by decide)
  have hw : Bound (dir 1 2) W 9 := hv.sub (hs.mul (along_degree hb 2))
  have hw₁ : Bound (axis 1) W 1 := by
    simpa [W,b] using hm.cancel hv₂ (by decide)
  have he : W = along (slice W 0) + along (slice W 1) * y K := by
    apply slice_ext
    intro j
    rw [slice_add,← pow_one (y K),slice_along_term,slice_along]
    match j with
    | 0 | 1 => simp
    | j+2 => rw [hw₁.slice_zero (by omega)]; simp
  refine ⟨a,b,slice W 0,d,slice W 1,?_,ha,hb,hw.slice_degree (by decide),hd,
    hw.slice_degree (by decide)⟩
  rw [sub_eq_iff_eq_add.mp hT]
  unfold tail
  rw [add_assoc _ (along (slice W 0)),← he]
  unfold W V U
  ring

end J2.Octic
