module

public import J2.Seven360.Fourth.Shot

/-! # The nonzero leading satellite and the initial vanishing range -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


theorem Shifted.start (p : Shifted Z z b c L B D) :
    observed Z z b c 1 0 2 = (B+D).eval 0*(L.eval 0^2)^2 := by
  rw [p.early (by decide) (by decide) (by decide) (by decide),
    show 2*2+0+1 = 0+5 from rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero]
  simp [shot,square]

theorem Shifted.anchor (p : Shifted Z z b c L B D)
    (he : observed Z z b c 0 0 3 = 0) (g : Chosen Z z b c 1 N)
    (hl : L.eval 0 ≠ 0) (hn : N.eval z ≠ 0) :
    (B+D).eval 0 ≠ 0 := by
  intro hz
  have hu : observed Z z b c 1 0 2 = 0 := by rw [p.start,hz,zero_mul]
  obtain ⟨R,hR⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero ..).trans hz)
  rw [p.early (by decide) (by decide) (by decide) (by decide),
    show 2*3+0+0 = 1+5 from rfl,coeff_X_pow_mul,hR,mul_assoc,
    show 1 = 0+1 from rfl,coeff_X_mul,coeff_zero_eq_eval_zero] at he
  have hr : R.eval 0 = 0 := by simpa [shot,square,hl] using he
  have hv : observed Z z b c 1 1 2 = 0 := by
    rw [p.early (by decide) (by decide) (by decide) (by decide),
      show 2*2+1+1 = 1+5 from rfl,coeff_X_pow_mul,hR,mul_assoc,
      show 1 = 0+1 from rfl,coeff_X_mul,coeff_zero_eq_eval_zero,eval_mul,hr,zero_mul]
  rw [← show 2*1 = 2 from rfl,g.top,pow_zero,one_mul] at hu
  rw [← show 2*1 = 2 from rfl,g.top,pow_one] at hv
  have hf := read_one N z
  rw [hu,hv,map_zero,mul_zero,add_zero,sub_zero] at hf
  obtain ⟨W,hW⟩ := hf
  exact hn (by rw [hW,eval_mul,base_zero,zero_mul])

theorem Aligned.small (p : Aligned Z z b c L B) (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : j ≤ 1)
    (hl : 5*i+j ≤ 5+2*k+1) : (block Z z b c i j).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l lh
  by_cases hk : l ≤ 2*i
  · rw [block_at hk,p _ _ _ hi' hj (by omega) (by omega),coeff_X_pow_mul',
      ite_eq_right (by omega)]
  exact block_above (by omega)

theorem Aligned.constant (p : Aligned Z z b c L B) (hj : j ≤ 1) :
    block Z z b c 1 j = C (observed Z z b c 1 j 2) := by
  have ht := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
    (p.small (i := 1) (k := 0) (by decide) (by decide) hj (by omega)))
  rw [block_at (by decide)] at ht
  exact ht

end Fourth

end J2.Seven360
