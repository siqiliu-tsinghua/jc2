module

public import J2.TwoFiftyFive.Nine.Layers
public import J2.TwoFiftyFive.Nine.Signature

/-! # The heavy-orbit quotient and its first derivative through order nine -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)
variable {r s : ℤ} {B : K}

variable {W : Plane K}

theorem face_preserves (hd : x K^m ∣ P) (r : ℤ) :
    x K^m ∣ face cornerWt r P := by
  apply x_pow_dvd
  intro d hh
  by_contra! hl
  have he := x_dvd_entry hd hl (d 1)
  rw [entry,idx_eta] at he
  exact mem_support_iff.mp hh (by rw [coeff_face,he,ite_self])

theorem quotient_bound (hp : Bound cornerWt P (-18)) (hq : Bound cornerWt Q (-27))
    (hs : Starts P 18) (hb : Bound (axis 0) W 9) (he : x K^10 ∣ y K^9*Q-P*W) :
    Bound cornerWt W (-18) := by
  by_cases hz : W = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨r,hr⟩ := top_exists cornerWt hz
  apply hr.bound.mono
  by_contra! hl
  have hh := face_preserves he (-18+r)
  have ht : Bound cornerWt (y K^9*Q) (-36) := ((bound_y K cornerWt).pow 9).mul hq
  rw [map_sub,ht.face_zero (by omega),zero_sub,dvd_neg,hp.face_mul hr.bound] at hh
  have hn : border (face cornerWt (-18) P) ≠ 0 := by
    intro h
    have hv := congrArg (fun p : Polynomial K => p.coeff 18) h
    rw [border_coeff,coeff_face,ite_eq_left (by norm_num [cornerWt,wt_inward]),
      Polynomial.coeff_zero] at hv
    exact mem_support_iff.mp hs.mem hv
  have hd := x_pow_cancel hn hh
  obtain ⟨d,hd'⟩ := support_nonempty.mpr hr.ne
  have hm := mem_support_iff.mp hd'
  have hm' : d ∈ W.support := mem_support_iff.mpr (fun hz =>
    hm (by rw [coeff_face,hz,ite_self]))
  have hu := hb d hm'
  rw [wt_axis] at hu
  have hv := x_dvd_entry hd (by omega : d 0 < 10) (d 1)
  rw [entry,idx_eta] at hv
  exact hm hv

theorem focus_dvd (hd : x K^m ∣ P) (r : ℤ) (i : ℕ) :
    Polynomial.X^m ∣ coeffX (focus r P) i := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  obtain ⟨d,hd',he⟩ := reindex_hit (mem_support_iff.mpr hn)
  rw [idx_eq_iff] at he
  have hv := x_dvd_entry hd (he.2.symm.trans_lt hj) (d 1)
  rw [entry,idx_eta] at hv
  exact mem_support_iff.mp hd' hv

theorem quotient_focus (hp : Bound cornerWt P (-18)) (hq : Bound cornerWt Q (-27))
    (hs : Starts P 18) (hb : Bound (axis 0) W 9) (he : x K^10 ∣ y K^9*Q-P*W) :
    let A := focus (-18) P
    let F := focus (-27) Q
    let U := focus (-18) W
    Bound cornerWt W (-18) ∧
    Polynomial.X^10 ∣ border F-border A*border U ∧
    Polynomial.X^10 ∣ coeffX F 1-(coeffX A 1*border U+border A*coeffX U 1) := by
  have hw := quotient_bound hp hq hs hb he
  have hy : Bound cornerWt (y K) (-1) := bound_y _ _
  have ht : focus (-1) (y K) = 1 := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],focus,reindex_term]
    norm_num [cornerWt,wt_inward]
  have ha := focus_mul (hy.pow 9) hq
  rw [focus_pow hy,ht,one_pow,one_mul] at ha
  have hf := focus_mul hp hw
  norm_num at ha hf
  have hd (i : ℕ) := focus_dvd he (-18+ -18) i
  simp only [map_sub,hf,show (-18:ℤ)+ -18 = -36 by decide,ha] at hd
  refine ⟨hw,?_,?_⟩
  · simpa using hd 0
  simpa [coeffX_sub,coeffX_mul,Finset.sum_range_succ,add_comm] using hd 1

theorem Sheet.quotient [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J)
    (ht : ExchangeData 2 P T a D) (hu : ExchangeData 3 Q U a D)
    (hw : x K^10 ∣ Nine.pole (a^2)^9*cross 15 U-cross 10 T*W)
    (hz : Moment.Box W 9 21) :
    let A := layer 2 (a^2) T
    let F := layer 3 (a^2) U
    let V := focus (-18) (center (a^2) W)
    Bound cornerWt (center (a^2) W) (-18) ∧
    Polynomial.X^10 ∣ border F-border A*border V ∧
    Polynomial.X^10 ∣ coeffX F 1-(coeffX A 1*border V+border A*coeffX V 1) := by
  have hb : Bound (axis 0) (center (a^2) W) 9 :=
    hz.left.subst (bound_x _ _) (bound_center (by decide) _)
  refine quotient_focus ht.reflected hu.reflected (ht.starts h.first h.monic h.plus) hb ?_
  have he := map_dvd (center (a^2)) hw
  have hp : center (a^2) (Nine.pole (a^2)) = y K := by simp [center,Nine.pole]
  have hx : center (a^2) (x K) = x K := by simp [center]
  rw [map_pow,hx,map_sub,map_mul,map_mul,map_pow,hp] at he
  exact he

theorem read_focus (hb : Bound cornerWt W (-18)) (hj : j ≤ 9) (i : ℕ) :
    (coeffX (focus (-18) W) i).coeff j = read W j i := by
  rw [coeffX_coeff,read]
  exact focus_entry hb (by omega)

end J2.TwoFiftyFive.Nine
