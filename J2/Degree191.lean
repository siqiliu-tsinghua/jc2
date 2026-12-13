module

public import J2.Degree188
public import J2.OneEightyNine.Rows

/-! # The Jacobian conjecture through degree 191 -/

@[expose] public section
namespace J2
open Sieve Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem OneEightyNine.exclude (h : Branch P Q H z 63 2 3 24 9 3 1 3 2 8)
    (hc : Centered P Q 2 3 54 9 24) : False := by
  obtain ⟨T,g⟩ := hc.toNormal.horizontal_data
  have hp : Top (axis 1) P 18 := g.minimal.horizontal g.left
  have hq : Top (axis 1) Q 27 := g.minimal.horizontal_right g.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  obtain ⟨ht,hd,_⟩ := top_row g
  have ha := pow_ne_zero n ht
  have hn := mul_ne_zero ha ht
  have he := at_eight h hp hr
  have hw := (he.bound hn).1
  obtain ⟨t,ht',ho⟩ := poles g hc hr ha hw
  have hb : Bound (dir 1 1) P 126 := by
    intro i hi
    have hh := degree_mem hi
    rw [degree_pair,g.data.left] at hh
    rw [wt_dir,mul_one,mul_one]
    omega
  have hl := hr.infinity hp.bound (by decide) ha ht hw h.minimal.keller (b := 1)
    (by rw [hd]; exact hb) (k := 6) (by decide) (by rw [hd])
  have h₁ := pow_ne_zero 3 (X_ne_zero (R := K))
  have h₂ := pow_ne_zero 3 (X_sub_C_ne_zero t)
  obtain ⟨k,hk⟩ := Residue.denominator hn hw (mul_ne_zero h₁ h₂)
    (by rw [natDegree_mul h₁ h₂,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C]; exact hl) ho
  exact he.impossible hn t k ht' hk

theorem MinBad.one_hundred_ninety_two_le (h : MinBad P Q) : 192 ≤ Q.totalDegree := by
  apply h.skip (lo := 189) (hi := 191) h.one_hundred_eighty_nine_le
  intro t ht
  rw [to191,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact OneEightyNine.exclude g.toBranch g.centered

theorem jc2_le_191 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 191 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 192 ≤ 191 by decide) (h.one_hundred_ninety_two_le.trans hd)

end J2
