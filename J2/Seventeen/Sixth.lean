module

public import J2.Seventeen.Bounds

/-! # The sixth square-root coefficient of the seventeenfold angle -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g s S M U Z : Polynomial K}

/-- A missing sixth coefficient would give a square of degree five. -/
theorem Pair.sixth (p : Pair f g) (h : Jet 1 2 7 f s) : s.coeff 6 ≠ 0 := by
  intro hz
  obtain ⟨S,M,U,Z,t,_⟩ := p.cut h (by decide) (by decide) hz
  have hs := t.small
  have hm := t.change
  have hu := t.tail
  have he := t.error
  have hd : M.natDegree = 4 := by
    have ht := (natDegree_add_le (S^2) (X^7*M)).trans (max_le_max le_rfl natDegree_mul_le)
    rw [← t.first,p.first,natDegree_pow,natDegree_X_pow] at ht
    omega
  have hw : (6*M*Z).natDegree ≤ 5 := by
    refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)
    rw [natDegree_ofNat]
    omega
  have hh := eq_of_low_congr (k := 6) (by rw [natDegree_pow]; omega : (U^2).natDegree ≤ 6)
    (hw.trans (by decide)) t.fourth
  have hx : (U^2).natDegree ≤ 5 := hh.symm ▸ hw
  rw [natDegree_pow] at hx
  have hb : 8 ≤ 7 + Z.natDegree := by
    have hl := (natDegree_add_le (S*U) (X^7*Z)).trans
      (max_le_max natDegree_mul_le natDegree_mul_le)
    rw [← sub_eq_iff_eq_add'.mp t.third,natDegree_pow,hd,natDegree_X_pow] at hl
    omega
  have hn : M ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; omega
  have hn' : Z ≠ 0 := by intro e; rw [e,natDegree_zero] at hb; omega
  have hd' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul (mul_ne_zero (by norm_num) hn) hn',
    natDegree_mul (by norm_num) hn,natDegree_ofNat,hd] at hd'
  omega

end J2.Seventeen
