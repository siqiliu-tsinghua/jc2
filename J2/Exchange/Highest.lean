module

public import J2.Transfer.Swap
public import J2.Local.Unpad

/-! # Reading a positive weight at a point of an inverted chart -/

@[expose] public section
noncomputable section
namespace J2.Exchange
open MvPolynomial Residue

variable {K : Type*} [Field K] {P U V : Plane K} {a b z : K}
  {w : Weight} {L M r : ℤ} {m : Exponent}

abbrev inner := inward 2 3
abbrev outer := dir 3 1

structure Leading (w : Weight) (U V : Plane K) (z a b : K) : Prop where
  left : Bound w U 1
  right : Bound w V 1
  first : Bound inner (center z (reindex w 1 1 U)) 0
  second : Bound inner (center z (reindex w 1 1 V)) (-2)
  hf : face inner 0 (center z (reindex w 1 1 U)) = C a
  hs : face inner (-2) (center z (reindex w 1 1 V)) = C b*y K
  an : a ≠ 0
  bn : b ≠ 0

namespace Leading
variable (h : Leading w U V z a b)
include h

theorem term (hm : wt ordinary m ≤ L) (ht : wt outer m ≤ r) (c : K) :
    face inner (r-3*L) (center z (reindex w L 1 (subst U V (monomial m c)))) =
      if wt outer m = r then
        monomial (idx (L-wt ordinary m).toNat (m 1)) (c*(a^m 0*b^m 1)) else 0 := by
  let i := (L-wt ordinary m).toNat
  have hx : Bound inner (x K) (-3) := bound_x K _
  have he : (i:ℤ)*(-3)+((m 0:ℤ)*0+m 1*(-2)) = wt outer m-3*L := by
    dsimp only [i]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hm),wt_ordinary,degree_pair,outer,wt_dir]
    push_cast
    ring
  have hb := ((hx.pow i).mul ((h.first.pow (m 0)).mul (h.second.pow (m 1)))).C_mul c
  rw [reindex_subst_term (v := ordinary) h.left h.right hm]
  simp only [map_mul (center z),map_pow (center z),show center z (C c) = C c from subst_C ..,
    show center z (x K) = x K from subst_x ..,show ordinary 0 = 1 from rfl,
    show ordinary 1 = 1 from rfl]
  split
  next heq =>
    rw [← heq,← he,face_C_mul,(hx.pow i).face_mul ((h.first.pow _).mul (h.second.pow _)),
      (h.first.pow _).face_mul (h.second.pow _),hx.face_pow,h.first.face_pow,h.second.face_pow,
      h.hf,h.hs,show face inner (-3) (x K) = x K from
        (isWeightedHomogeneous_X K inner 0).weightedHomogeneousComponent_same,
      monomial_pair,idx_left,idx_right,map_mul C,map_mul C,map_pow C,map_pow C,mul_pow]
    dsimp only [i]
    ring
  next hn =>
    exact hb.face_zero (by omega)

theorem bound (hp : Bound ordinary P L)
    (hu : Bound inner (center z (reindex w L 1 (subst U V P))) (M-3*L)) :
    Bound outer P M := by
  by_cases hn : P = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨r,hr⟩ := top_exists outer hn
  refine hr.bound.mono (le_of_not_gt fun hlt => ?_)
  obtain ⟨m,hm⟩ := support_nonempty.mpr hr.ne
  obtain ⟨hm,he⟩ := mem_face_iff.mp hm
  let d := idx (L-wt ordinary m).toNat (m 1)
  have hz := congrArg (fun F => F.coeff d)
    (hu.face_zero (show M-3*L < r-3*L by omega))
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,coeff_sum,show (0 : Plane K).coeff d = 0 by simp,
    Finset.sum_eq_single_of_mem m hm] at hz
  · rw [h.term (hp _ hm) (hr.bound _ hm),ite_eq_left he,coeff_monomial,
      ite_eq_left rfl] at hz
    exact mul_ne_zero (mem_support_iff.mp hm)
      (mul_ne_zero (pow_ne_zero _ h.an) (pow_ne_zero _ h.bn)) hz
  intro u hu hne
  rw [h.term (hp _ hu) (hr.bound _ hu)]
  split
  · rw [coeff_monomial,ite_eq_right]
    intro hh
    have hi := hp _ hu
    have hj := hp _ hm
    unfold d at hh
    rw [idx_eq_iff] at hh
    simp only [wt_ordinary,degree_pair] at hh hi hj
    exact hne (exp_ext (by omega) hh.2)
  simp

end Leading
end J2.Exchange
