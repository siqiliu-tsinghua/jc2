module

public import J2.Good.Blowup
public import J2.Good.Closed
public import J2.GD.Orders

/-! # Simultaneous normalization around a zero of the angular polynomial -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

/-- An inverse dilation, with the specified coefficient left unchanged. -/
def resize (n : ℕ) (d : K) (A : K[X]) := C (d^n)*Good.dilate d⁻¹ A

theorem resize_lo (A : K[X]) (hd : d ≠ 0) (hi : i ≤ n) :
    (resize n d A).coeff i = A.coeff i*d^(n-i) := by
  rw [resize,← one_mul (d^n),rescale_coeff hd hi,mul_one]

theorem resize_top (A : K[X]) (hd : d ≠ 0) (n : ℕ) :
    (resize n d A).coeff n = A.coeff n := by
  rw [resize_lo A hd le_rfl,Nat.sub_self,pow_zero,mul_one]

theorem resize_hi (A : K[X]) (hd : d ≠ 0) (hi : n ≤ i) :
    (resize n d A).coeff i = A.coeff i*d⁻¹^(i-n) := by
  rw [resize,coeff_C_mul,coeff_dilate,show d⁻¹^i = d⁻¹^n*d⁻¹^(i-n) by
    rw [← pow_add,Nat.add_sub_of_le hi]]
  rw [mul_left_comm,← mul_assoc (d^n),← mul_pow,mul_inv_cancel₀ hd,one_pow,one_mul]

theorem resize_deg (A : K[X]) (d : K) (n : ℕ) : (resize n d A).natDegree ≤ A.natDegree :=
  (natDegree_C_mul_le ..).trans (Good.dilate_degree ..)

structure Lower (n m : ℕ) (A B : K[X]) (d : K) (R : ValuationSubring K) : Prop where
  nd : d ≠ 0
  first : ∀ i < n, (resize n d A).coeff i ∈ R
  second : ∀ j < m, (resize m d B).coeff j ∈ R
  survives : (∃ i < n, (resize n d A).coeff i = 1) ∨ (∃ j < m, (resize m d B).coeff j = 1)

def Wide (n m : ℕ) (A B : K[X]) : Prop :=
  (∃ i < n, A.coeff i ≠ 0) ∨ (∃ j < m, B.coeff j ≠ 0)

theorem Lower.wide (h : Lower n m A B d R) (ha : RedPoly R (resize n d A) F)
    (hb : RedPoly R (resize m d B) G) : Wide n m F G := by
  rcases h.survives with ⟨i,hi,he⟩ | ⟨i,hi,he⟩
  · exact Or.inl ⟨i,hi,((ha.coeff i).eq (Red.one _) he).trans_ne one_ne_zero⟩
  exact Or.inr ⟨i,hi,((hb.coeff i).eq (Red.one _) he).trans_ne one_ne_zero⟩

theorem wide [IsAlgClosed K] (R : ValuationSubring K) (hw : Wide n m A B) :
    ∃ d, Lower n m A B d R := by
  let q : Fin n ⊕ Fin m → K := Sum.elim (fun i => A.coeff i.val) (fun j => B.coeff j.val)
  let e : Fin n ⊕ Fin m → ℕ := Sum.elim (fun i => n-i.val) (fun j => m-j.val)
  have hq : ∃ i, q i ≠ 0 := by
    rcases hw with ⟨i,hi,he⟩ | ⟨i,hi,he⟩
    · exact ⟨.inl ⟨i,hi⟩,he⟩
    exact ⟨.inr ⟨i,hi⟩,he⟩
  obtain ⟨d,hd,h,i,hi⟩ := Good.weighted R q e (by
    rintro (i|j)
    · exact Nat.sub_pos_of_lt i.isLt
    exact Nat.sub_pos_of_lt j.isLt) hq
  refine ⟨d,hd,fun k hk => ?_,fun k hk => ?_,?_⟩
  · rw [resize_lo _ hd hk.le]; exact h (.inl ⟨k,hk⟩)
  · rw [resize_lo _ hd hk.le]; exact h (.inr ⟨k,hk⟩)
  cases i with
  | inl i => exact Or.inl ⟨_,i.isLt,(resize_lo _ hd i.isLt.le).trans hi⟩
  | inr i => exact Or.inr ⟨_,i.isLt,(resize_lo _ hd i.isLt.le).trans hi⟩

theorem source_wide (h : 3*A*derivative B-4*derivative A*B = C J)
    (hj : J ≠ 0) (hn : 0 < n) (hm : 0 < m) : Wide n m A B := by
  by_contra he
  unfold Wide at he
  push Not at he
  apply hj
  have hx := congrArg (eval 0) h
  simp only [eval_sub,eval_mul,← coeff_zero_eq_eval_zero,he.1 0 hn,he.2 0 hm,
    zero_mul,mul_zero,sub_zero,coeff_C_zero] at hx
  exact hx.symm

theorem unit_first (ha : RedPoly R A F) (hd : d ≠ 0)
    (hi : i < n) (hz : F.coeff i = 0) (he : (resize n d A).coeff i = 1) :
    Red R d⁻¹ 0 := by
  rw [resize_lo _ hd hi.le] at he
  have hu : Red R (d⁻¹^(n-i)) 0 := by
    have hh := ha.coeff i
    rw [hz,show A.coeff i = d⁻¹^(n-i) by
      rw [inv_pow,← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hd)]; exact he] at hh
    exact hh
  exact Red.small_of_power hu (by omega)

theorem Lower.shrink (h : Lower n m A B d R) (ha : RedPoly R A F) (hb : RedPoly R B G)
    (hf : ∀ i < n, F.coeff i = 0) (hg : ∀ i < m, G.coeff i = 0) : Red R d⁻¹ 0 := by
  rcases h.survives with ⟨i,hi,he⟩ | ⟨i,hi,he⟩
  · exact unit_first ha h.nd hi (hf _ hi) he
  exact unit_first hb h.nd hi (hg _ hi) he

theorem around (ha : RedPoly R A F) (hn : F.coeff n ≠ 0)
    (hd : d ≠ 0) (hs : Red R d⁻¹ 0) (hl : ∀ i < n, (resize n d A).coeff i ∈ R) :
    ∃ U, RedPoly R (resize n d A) U ∧ U.natDegree = n := by
  obtain ⟨U,hU⟩ := RedPoly.of_integral (A := R) (f := resize n d A) (by
    intro i
    rcases lt_or_ge i n with hi|hi
    · exact hl i hi
    rw [resize_hi _ hd hi]
    exact ((ha.coeff i).mul (hs.pow _)).mem)
  have he := (hU.coeff n).eq (ha.coeff n) (resize_top _ hd n)
  exact ⟨_,hU,le_antisymm (ha.near hn hs hU) (le_natDegree_of_ne_zero (he.trans_ne hn))⟩

end J2.Integral364
