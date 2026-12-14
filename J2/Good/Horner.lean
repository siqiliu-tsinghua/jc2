module

public import J2.Good.Plane
public import J2.Check.Horner

/-! # Integral roots when the reversed equation has a unit constant -/

@[expose] public section
noncomputable section
namespace J2
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {x y : K}
    {s t : ResidueField A} {n : ℕ}

namespace Good.Red

theorem inv (h : Red A x s) (hs : s ≠ 0) : Red A x⁻¹ s⁻¹ :=
  (Red.one A).solve h hs (mul_inv_cancel₀ (h.ne hs)) (mul_inv_cancel₀ hs)

theorem of_eq_zero (h : Red A x s) (hx : x = 0) : s = 0 := h.unique (hx.symm ▸ Red.zero A)

theorem reciprocal (hx : x ∉ A) : Red A x⁻¹ 0 := by
  obtain ⟨s,h⟩ := Red.exists_of_mem ((A.mem_or_inv_mem x).resolve_left hx)
  by_cases hs : s = 0
  · exact hs ▸ h
  have hm := (h.inv hs).mem
  rw [inv_inv] at hm
  exact (hx hm).elim

theorem root (h : Red A (x^n) s) (hn : 0 < n) :
    ∃ t, Red A x t ∧ t^n = s := by
  suffices x ∈ A by
    obtain ⟨t,ht⟩ := Red.exists_of_mem this
    exact ⟨t,ht,(ht.pow n).unique h⟩
  by_contra hx
  have hv := h.mul ((reciprocal hx).pow n)
  have hz : x ≠ 0 := by intro he; exact hx (he.symm ▸ A.zero_mem)
  rw [← mul_pow,mul_inv_cancel₀ hz,one_pow,zero_pow hn.ne',mul_zero] at hv
  exact zero_ne_one (hv.unique (Red.one _))

end Good.Red

namespace Check.Horner

theorem val_append (x : K) (l r : List ℤ) :
    val x (l++r) = val x l+x^l.length*val x r := by
  induction l with
  | nil => simp [val]
  | cons a l ih =>
    rw [List.cons_append,val,ih,val,List.length_cons,pow_succ]
    ring

theorem val_flip (hx : x ≠ 0) (l : List ℤ) :
    x*val x l.reverse = x^l.length*val x⁻¹ l := by
  induction l with
  | nil => simp [val]
  | cons a l ih =>
    rw [List.reverse_cons,val_append,List.length_reverse,List.length_cons,val,val,val,
      mul_add,ih,pow_succ]
    field_simp
    ring

theorem reduce_root {l : List ℤ} (h : val x l = 0) (hn : val (0 : ResidueField A) l.reverse ≠ 0) :
    ∃ t, Red A x t ∧ val t l = 0 := by
  suffices x ∈ A by
    obtain ⟨t,ht⟩ := Red.exists_of_mem this
    exact ⟨t,ht,(red ht _).of_eq_zero h⟩
  by_contra hx
  apply hn
  apply (red (Red.reciprocal hx) _).of_eq_zero
  have hz : x ≠ 0 := by intro he; exact hx (he.symm ▸ A.zero_mem)
  apply mul_left_cancel₀ (inv_ne_zero hz)
  rw [val_flip (inv_ne_zero hz),inv_inv,h,mul_zero,mul_zero]

end Check.Horner

end J2
