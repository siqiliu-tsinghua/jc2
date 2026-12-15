module

public import J2.Poles.Principal
public import J2.Residue.PowerDirection

/-! # The extreme residue of a nonmonic column

When the X-degree of the highest coefficient is E, a surviving
coefficient at or beyond F−E forces a unique pole on every positive
outer slope. This applies to any two exterior degrees.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {r s D c B k E F n m i l : ℕ}
    {J : K} {f W : Polynomial K} {w : Weight}

theorem Residue.Table.poly (h : Table P Q R m n l) : Poly P Q m (slice R (m-1)) := by
  obtain ⟨L,_,he⟩ := h.div
  exact ⟨h.monic.bound,by rw [h.monic.top]; simp,1,R,by simp,⟨h.low,L,by simpa using he⟩,
    by rw [h.monic.top,one_mul,one_mul]⟩

theorem Residue.Poly.pure_power [CharZero K] [IsAlgClosed K] (h : Poly P (Q^n) m W)
    (hpow : 0 < n)
    (hm : 0 < m) (ht : (slice P m).natDegree = E)
    (hj : Source P Q E F (↑c)) (hc : c ≤ E+F)
    (hi : W.coeff i ≠ 0) (hi' : F*n ≤ E+i) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P E m) : ∃ z : K, PureCorner w P E m z := by
  have hn : W ≠ 0 := fun he => hi (by rw [he,Polynomial.coeff_zero])
  have hw : dir (w 0) (w 1) = w := by funext t; fin_cases t <;> rfl
  obtain ⟨z,p,hl,hle,hz,he⟩ := h.power_direction hpow hm
    (a := w 0) (b := w 1) (r := wt w (idx E m)) (by rwa [hw]) hx
    (by rw [ht,wt_idx]) hn hj (by omega) (by rw [wt_idx]; nlinarith) (by
      rw [wt_idx]
      have := mul_nonneg (mul_nonneg hx.le (Int.natCast_nonneg c)) (Int.natCast_nonneg m)
      linear_combination this)
  rw [hw] at hz
  rw [wt_idx] at he
  have hd := Polynomial.le_natDegree_of_ne_zero hi
  have hb : (m:ℤ)*w 1 ≤ p*w 1 := by
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx.le (show (↑(F*n:ℕ):ℤ)-E-W.natDegree ≤ 0 by omega))
      (Int.natCast_nonneg p)
    linear_combination he + hh
  have heq := le_antisymm hle (Int.ofNat_le.mp (le_of_mul_le_mul_right hb hy))
  have hv : idx E m ∈ P.support := by
    apply mem_support_iff.mpr
    change entry P E m ≠ 0
    rw [← slice_coeff,← ht,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr h.nonzero
  have htop := top_of_mem hp hv rfl
  have hf : (faceCol w (wt w (idx E m)) P).natDegree = m := by
    have lo := htop.faceCol_order hx.ne' hv rfl
    rw [idx_right] at lo
    obtain ⟨d,hD,_,hY⟩ := htop.faceCol_term hx.ne'
    have hh := h.height d hD
    rw [wt_axis,hY] at hh
    omega
  exact ⟨z,full_multiplicity (htop.faceCol_ne hx.ne') hf (hz.trans heq)⟩

theorem Residue.Poly.pure_corner [CharZero K] [IsAlgClosed K] (h : Poly P Q m W)
    (hm : 0 < m) (ht : (slice P m).natDegree = E)
    (hj : Source P Q E F (↑c)) (hc : c ≤ E+F)
    (hi : W.coeff i ≠ 0) (hi' : F ≤ E+i) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P E m) : ∃ z : K, PureCorner w P E m z := by
  exact (show Poly P (Q^1) m W from by simpa using h).pure_power (by decide) hm ht hj hc hi
    (by simpa using hi') hx hy hp

namespace Poles.Principal

section
variable (h : Principal r s D c B k n P Q f W J)
include h

theorem source : Source P Q (r*D) (s*D) c :=
  ⟨J,by rw [← Nat.cast_add,← add_mul,← Nat.cast_sub h.bound,Int.toNat_natCast]; exact h.equation⟩

theorem flip : Source Q P (s*D) (r*D) c := by
  obtain ⟨a,he⟩ := h.source
  refine ⟨-a,?_⟩
  rw [map_neg,add_comm (↑(s*D:ℕ):ℤ)]
  unfold localJac at he ⊢
  linear_combination -he

theorem origin : idx 0 (r*B) ∈ P.support := by
  have hh := h.poly.origin
  rw [slice_border,border_coeff] at hh
  exact mem_support_iff.mpr (hh.trans_ne one_ne_zero)

theorem other_top : (slice Q (s*B)).eval 0 = 1 := by
  have hd : (f^s).natDegree = s*B := by rw [Polynomial.natDegree_pow,h.deg]
  rw [slice_border,h.second,← hd]; exact (h.monic.pow s).coeff_natDegree

theorem shear (hl : 0 < l) (z : K) :
    Principal r s D c B k n (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f W J := by
  have he : shiftY l z = moveY (-(Polynomial.C z*Polynomial.X^l)) := by simp [shiftY,moveY]
  refine ⟨h.monic,h.deg,h.root,h.clock,?_,?_,h.jn,?_,h.bound,h.pos,
    by rw [he]; exact h.poly.move h.pos _,by rw [he,h.poly.height.slice_moveY,h.top],
    h.secondHeight.subst (bound_x _ _) (bound_shiftY (by simp [axis]) _)⟩
  · rw [border_shear _ hl,h.first]
  · rw [border_shear _ hl,h.second]
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]

theorem chart (hr : 1 < r) (hs : r < s) (hco : r.Coprime s) (hd : 0 < D)
    (hk : D < c*k) : Chart P Q r s D c k :=
  ⟨hr,hs,hco,hd,hk,h.bound,Double.Column.starts h.first h.monic.ne_zero h.root,
    Double.Column.starts h.second h.monic.ne_zero h.root,J,h.jn,h.equation⟩

open Polynomial in
theorem tall (he : 0 < r*D) (hc : 0 < c) (hk : 0 < k) (hl : k < B)
    (hd : r*D < c*(r*B)) : Tall P (↑(r*D:ℕ)) c (f^r) := by
  have hn := pow_ne_zero r h.monic.ne_zero
  have hr : 0 < r := Nat.pos_of_mul_pos_right he
  have hy : (f^r).natDegree = r*B := by rw [natDegree_pow,h.deg]
  have ht : (f^r).rootMultiplicity 0 = r*k := by rw [order_pow h.monic.ne_zero,h.root]
  refine ⟨by exact_mod_cast he,by exact_mod_cast hc,layer_border h.first hn _,?_,?_⟩
  · exact not_full_of_order hn (z := 0) (by rw [ht]; exact Nat.mul_pos hr hk)
      (by rw [ht,hy]; exact Nat.mul_lt_mul_of_pos_left hl hr)
  · rw [hy]; exact_mod_cast hd

theorem right [CharZero K] [IsAlgClosed K] (he : 0 < r*D) (hf : 0 < s*D) (hc : 0 < c)
    (hk : 0 < k) (hl : k < B) (hd : r*D < c*(r*B))
    (hp : Bound (axis 0) P (↑(r*D:ℕ))) : Bound (axis 0) Q (↑(s*D:ℕ)) := by
  have ht := h.tall he hc hk hl hd
  have hi : (↑((r+s)*D-c:ℕ):ℤ) = ↑(r*D:ℕ)+↑(s*D:ℕ)-(c:ℤ) := by
    rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]
  exact (ht.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn hi h.equation).1.right (by exact_mod_cast he) (by exact_mod_cast hf)
      h.origin h.pos hp h.poly.height

end

variable [CharZero K] [IsAlgClosed K] (h : Principal r s D c B k (r*D) P Q f W J)
include h

theorem pure (hi : W.coeff i ≠ 0) (hi' : s*D ≤ r*D+i) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P (r*D) (r*B)) : ∃ z : K, PureCorner w P (r*D) (r*B) z :=
  h.poly.pure_corner h.pos h.top h.source (by rw [← add_mul]; exact h.bound) hi hi' hx hy hp

omit [IsAlgClosed K] in
theorem lower_of_pure
    (test : ∀ {U V : Plane K} {v : Weight}, Principal r s D c B k (r*D) U V f W J →
      0 < v 0 → 0 < v 1 → CornerBound v U (r*D) (r*B) → ∃ z : K, PureCorner v U (r*D) (r*B) z)
    (hp : CornerBound (dir 1 l) P (r*D) (r*B)) :
    ∃ U V, Principal r s D c B k (r*D) U V f W J ∧ Bound (axis 0) U (↑(r*D:ℕ)) ∧
      slice U (r*B) = slice P (r*B) := by
  induction l generalizing P Q with
  | zero =>
    have hw : dir 1 (↑(0:ℕ)) = axis 0 := by funext t; fin_cases t <;> rfl
    exact ⟨P,Q,h,by unfold CornerBound at hp; rw [hw] at hp; simpa using hp,rfl⟩
  | succ l ih =>
    obtain ⟨z,hz⟩ := test h (by simp) (by simp) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := l+1) (by simp)
    have hh := h.shear (by omega : 0 < l+1) z
    suffices hU : CornerBound (dir 1 (↑l)) (subst (x K) (shiftY (l+1) z) P) (r*D) (r*B) by
      obtain ⟨U,V,g,hb',hs⟩ := ih hh hU
      refine ⟨U,V,g,hb',hs.trans ?_⟩
      rw [show shiftY (l+1) z = moveY (-(Polynomial.C z*Polynomial.X^(l+1))) by simp [shiftY,moveY],
        h.poly.height.slice_moveY]
    refine advance_corner hb hm h.pos (by simp) (by simp) (by simp) ?_
    intro u t hu ht h₁
    refine test hh ?_ ?_ h₁
    · simp only [blend,dir_zero,mul_one]; omega
    · simp only [blend,dir_one]
      exact add_pos_of_pos_of_nonneg (mul_pos hu (by omega)) (mul_nonneg ht.le (by omega))

theorem lower_preserve (hi : W.coeff i ≠ 0) (hi' : s*D ≤ r*D+i)
    (hp : CornerBound (dir 1 l) P (r*D) (r*B)) :
    ∃ U V, Principal r s D c B k (r*D) U V f W J ∧ Bound (axis 0) U (↑(r*D:ℕ)) ∧
      slice U (r*B) = slice P (r*B) :=
  h.lower_of_pure (fun g => g.pure hi hi') hp

theorem lower (hi : W.coeff i ≠ 0) (hi' : s*D ≤ r*D+i)
    (hp : CornerBound (dir 1 l) P (r*D) (r*B)) :
    ∃ U V, Principal r s D c B k (r*D) U V f W J ∧ Bound (axis 0) U (↑(r*D:ℕ)) := by
  obtain ⟨U,V,g,hb,_⟩ := h.lower_preserve hi hi' hp
  exact ⟨U,V,g,hb⟩

end Poles.Principal
end J2
