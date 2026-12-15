module

public import J2.Poles.PrincipalPlace
public import J2.Residue.SwitchedPoly

/-! # Lowering a partial crossing from the pole of a switched power -/

@[expose] public section
noncomputable section
namespace J2.Poles.Principal
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {r s D c B k n i l p : ℕ} {f W S : Polynomial K} {J : K}
    (h : Principal r s D c B k n P Q f W J)
include h

theorem left_of_right (he : 0 < r*D) (hf : 0 < s*D) (hc : 0 < c)
    (hk : 0 < k) (hl : k < B) (hd : s*D < c*(s*B))
    (hp : Bound (axis 0) Q (↑(s*D:ℕ))) : Bound (axis 0) P (↑(r*D:ℕ)) := by
  have hs : 0 < s := Nat.pos_of_mul_pos_right hf
  have hn := pow_ne_zero s h.monic.ne_zero
  have hy : (f^s).natDegree = s*B := by rw [natDegree_pow,h.deg]
  have ht : (f^s).rootMultiplicity 0 = s*k := by rw [order_pow h.monic.ne_zero,h.root]
  have hv : Tall Q (↑(s*D:ℕ)) c (f^s) :=
    ⟨by exact_mod_cast hf,by exact_mod_cast hc,layer_border h.second hn _,
      not_full_of_order hn (z := 0) (by rw [ht]; exact Nat.mul_pos hs hk)
        (by rw [ht,hy]; exact Nat.mul_lt_mul_of_pos_left hl hs),by rw [hy]; exact_mod_cast hd⟩
  have hi : (↑((r+s)*D-c:ℕ):ℤ) = ↑(s*D:ℕ)+↑(r*D:ℕ)-(c:ℤ) := by
    rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add,add_comm]
  have hj : localJac (↑(s*D:ℕ)) (↑(r*D:ℕ)) Q P =
      MvPolynomial.C (-J)*x K^((r+s)*D-c) := by
    rw [map_neg,neg_mul,← h.equation]
    unfold localJac
    ring
  have ho : idx 0 (s*B) ∈ Q.support := by
    have hh := h.other_top
    rw [slice_border,border_coeff] at hh
    exact MvPolynomial.mem_support_iff.mpr (hh.trans_ne one_ne_zero)
  exact (hv.outer (layer_border h.first (pow_ne_zero _ h.monic.ne_zero) _)
    (neg_ne_zero.mpr h.jn) hi hj).1.right (by exact_mod_cast hf) (by exact_mod_cast he)
      ho (Nat.mul_pos hs (by omega)) hp h.secondHeight

theorem switched_lower (hs : Poly Q (P^p) (s*B) S) (hpow : 0 < p) (hm : 0 < s*B)
    (ht : (slice Q (s*B)).natDegree = s*D) (hi : S.coeff i ≠ 0) (hi' : r*D*p ≤ s*D+i)
    (hp : CornerBound (dir 1 l) Q (s*D) (s*B)) :
    ∃ U V, Principal r s D c B k n U V f W J ∧ Bound (axis 0) V (↑(s*D:ℕ)) ∧
      slice U (r*B) = slice P (r*B) := by
  have hc : c ≤ s*D+r*D := by rw [add_comm,← add_mul]; exact h.bound
  induction l generalizing P Q with
  | zero =>
    have hw : dir 1 (↑(0:ℕ)) = axis 0 := by funext t; fin_cases t <;> rfl
    exact ⟨P,Q,h,by unfold CornerBound at hp; rw [hw] at hp; simpa using hp,rfl⟩
  | succ l ih =>
    obtain ⟨z,hz⟩ := hs.pure_power hpow hm ht h.flip hc hi hi' (by simp) (by simp) hp
    obtain ⟨hb,hk⟩ := hz.translate hp (by simp) (n := l+1) (by simp)
    have hh := h.shear (by omega : 0 < l+1) z
    have hy : shiftY (l+1) z = moveY (-(C z*X^(l+1))) := by simp [shiftY,moveY]
    have hs' : Poly (subst (x K) (shiftY (l+1) z) Q)
        ((subst (x K) (shiftY (l+1) z) P)^p) (s*B) S := by
      rw [hy,← map_pow]
      exact hs.move hm _
    have ht' : (slice (subst (x K) (shiftY (l+1) z) Q) (s*B)).natDegree = s*D := by
      rw [hy,h.secondHeight.slice_moveY,ht]
    suffices hU : CornerBound (dir 1 (↑l)) (subst (x K) (shiftY (l+1) z) Q) (s*D) (s*B) by
      obtain ⟨U,V,g,hb',he⟩ := ih hh hs' ht' hU
      exact ⟨U,V,g,hb',he.trans (by rw [hy,h.poly.height.slice_moveY])⟩
    refine advance_corner hb hk hm (by simp) (by simp) (by simp) ?_
    intro u t hu ht h₁
    refine hs'.pure_power hpow hm ht' hh.flip hc hi hi' ?_ ?_ h₁
    · simp only [blend,dir_zero,mul_one]; omega
    · simp only [blend,dir_one]
      exact add_pos_of_pos_of_nonneg (mul_pos hu (by omega)) (mul_nonneg ht.le (by omega))

end J2.Poles.Principal
