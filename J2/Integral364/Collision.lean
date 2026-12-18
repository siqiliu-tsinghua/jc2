module

public import J2.Integral364.Shrink

/-! # A reduced sixfold root must carry at least eleven zeros of the difference -/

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

theorem no_short [CharP K 19] (hu : A.natDegree = 6) (hv : B.natDegree = 8)
    (he : E ≠ 0) (hh : E.natDegree < 11) (ha : A.coeff 0 = 0)
    (hw : Wide 6 8 A B) (hf : 4*derivative A*E-A*derivative E = 0)
    (hg : 3*derivative B*E-B*derivative E = 0) : False := by
  have han := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hbn := ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)
  have hx := Good.orders 19 4 1 han he (by norm_num; linear_combination hf) 0
  have hy := Good.orders 19 3 1 hbn he (by norm_num; linear_combination hg) 0
  have h₀ := (rootMultiplicity_pos han).mpr (show A.IsRoot 0 by
    rw [IsRoot.def,← coeff_zero_eq_eval_zero,ha])
  have h₁ := order_le_degree A 0
  have h₂ := order_le_degree B 0
  have h₃ := order_le_degree E 0
  have finite : ∀ a : Fin 7, ∀ b : Fin 9, ∀ e : Fin 11, 0 < a.val →
      4*a.val % 19 = 1*e.val % 19 → 3*b.val % 19 = 1*e.val % 19 →
      a.val = 6 ∧ b.val = 8 := by decide +kernel
  obtain ⟨hp,hq⟩ := finite ⟨A.rootMultiplicity 0,by omega⟩
    ⟨B.rootMultiplicity 0,by omega⟩ ⟨_,h₃.trans_lt hh⟩ h₀ hx hy
  rcases hw with ⟨i,hi,hn⟩|⟨j,hj,hn⟩
  · exact hn (zero_rows han hp _ hi)
  exact hn (zero_rows hbn hq _ hj)

theorem terminal_near [IsAlgClosed K] [CharP (ResidueField R) 19]
    (h : Primitive A B E)
    (he : RedPoly R E H) (hd : Red R d⁻¹ 0) (hn : d ≠ 0)
    (hh : H.coeff i ≠ 0) (hi : i < 11)
    (hu : RedPoly R (resize 6 d A) U) (hu' : U.natDegree = 6)
    (hv : RedPoly R (resize 8 d B) V) (hv' : V.natDegree = 8)
    (hz : A.coeff 0 = 0) (hw : Wide 6 8 U V) : False := by
  have hem : Good.dilate d⁻¹ E ≠ 0 := by
    intro heq
    have hc := congrArg (fun p : K[X] => p.coeff i) heq
    rw [coeff_dilate,coeff_zero] at hc
    exact mul_ne_zero ((he.coeff _).ne hh) (pow_ne_zero _ (inv_ne_zero hn)) hc
  obtain ⟨v,M,_,hm,hM⟩ := RedPoly.primitive R hem
  have hl := loss he hh hi hd hm
  have hu₀ := hu.coeff 0
  rw [resize_lo _ hn (by decide),hz,zero_mul] at hu₀
  obtain ⟨h₁,h₂⟩ := h.shrink hn v
  have hp := ((((RedPoly.ofNat R 4).mul hu.deriv).mul hm).sub (hu.mul hm.deriv)).eq
    (hl.const.mul (hv.pow 2)) h₁
  have hq := ((((RedPoly.ofNat R 3).mul hv.deriv).mul hm).sub (hv.mul hm.deriv)).eq
    (hl.const.mul (hu.pow 3)) h₂
  rw [map_zero,zero_mul] at hp hq
  exact no_short hu' hv' hM ((he.near hh hd hm).trans_lt hi) (hu₀.unique (Red.zero R)) hw hp hq

end J2.Integral364
