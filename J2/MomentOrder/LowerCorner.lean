module

public import J2.MomentOrder.Sharp
public import J2.MomentOrder.Polynomial

/-! # Lowering a nonmonic corner with a higher moment -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q : Plane K} {W A f : K[X]} {J : K}
    {d i r s D c B k l : ℕ} {w : Weight}

variable [CharZero K] [IsAlgClosed K]

/-- A surviving moment at index F-E gives a pure outer corner whenever
the inherited step rules out all proper proportions. -/
theorem corner (h : Principal r s D c B k (r*D) P Q f W J)
    (hz : Below P Q (r*B) d) (hm : Poly P (y K^d*Q) (r*B) A)
    (hi : A.coeff i ≠ 0) (hi' : s*D ≤ r*D+i) (he : 0 < r*D)
    (hc : 0 < c) (hk : 0 < k) (hl : k < B) (hd : r*D < c*(r*B))
    (test : ∀ n q : ℕ, 0 < n → n ≤ r*B → q ≤ d → (d+1)*n = (q+1)*(r*B) →
      r*D ∣ c*n → n = r*B)
    (hx : 0 < w 0) (hy : 0 < w 1) (hp : CornerBound w P (r*D) (r*B)) :
    ∃ z : K, PureCorner w P (r*D) (r*B) z := by
  apply pure hm hz h.pos h.top h.source (by rw [← add_mul]; exact h.bound) hi hi' hx hy hp
  intro z n q hn hn' ho hq heq
  apply test n q hn hn' hq heq
  have htop : Top w P (wt w (idx (r*D) (r*B))) := by
    refine top_of_mem hp ?_ rfl
    apply MvPolynomial.mem_support_iff.mpr
    change entry P (r*D) (r*B) ≠ 0
    rw [← slice_coeff,← h.top,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.poly.nonzero
  have h₁ : w 0*↑(r*D:ℕ) < wt w (idx (r*D) (r*B)) := by
    rw [wt_idx,mul_comm (w 0)]
    exact lt_add_of_pos_right _ (mul_pos (Int.natCast_pos.mpr h.pos) hy)
  have ht := h.tall he hc hk hl hd
  have h₂ : (↑((r+s)*D-c:ℕ):ℤ) = ↑(r*D:ℕ)+↑(s*D:ℕ)-(c:ℤ) := by
    rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]
  have hu := (ht.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn h₂ h.equation).2 hy hx.ne' h₁ htop z
  rw [ho] at hu
  exact_mod_cast hu.2

theorem lower_corner (h : Principal r s D c B k (r*D) P Q f W J)
    (hz : Below P Q (r*B) d) (hm : Poly P (y K^d*Q) (r*B) A)
    (hi : A.coeff i ≠ 0) (hi' : s*D ≤ r*D+i) (he : 0 < r*D)
    (hc : 0 < c) (hk : 0 < k) (hl : k < B) (hd : r*D < c*(r*B))
    (test : ∀ n q : ℕ, 0 < n → n ≤ r*B → q ≤ d → (d+1)*n = (q+1)*(r*B) →
      r*D ∣ c*n → n = r*B)
    (hp : CornerBound (dir 1 l) P (r*D) (r*B)) :
    ∃ U V, Principal r s D c B k (r*D) U V f W J ∧
      Bound (axis 0) U (↑(r*D:ℕ)) ∧ slice U (r*B) = slice P (r*B) := by
  induction l generalizing P Q with
  | zero =>
    have hw : dir 1 (↑(0:ℕ)) = axis 0 := by funext t; fin_cases t <;> rfl
    exact ⟨P,Q,h,by unfold CornerBound at hp; rw [hw] at hp; simpa using hp,rfl⟩
  | succ l ih =>
    obtain ⟨z,hp'⟩ := corner h hz hm hi hi' he hc hk hl hd test (by simp) (by simp) hp
    obtain ⟨hb,hc'⟩ := hp'.translate hp (by simp) (n := l+1) (by simp)
    have hh := h.shear (by omega : 0 < l+1) z
    have ht : shiftY (l+1) z = moveY (-(C z*X^(l+1))) := by simp [shiftY,moveY]
    have ha := move hm hz h.pos (-(C z*X^(l+1)))
    have hu : Below (subst (x K) (shiftY (l+1) z) P)
        (subst (x K) (shiftY (l+1) z) Q) (r*B) d := by
      rw [ht]; exact Below.move hz h.pos _
    rw [← ht] at ha
    suffices hw : CornerBound (dir 1 (↑l)) (subst (x K) (shiftY (l+1) z) P) (r*D) (r*B) by
      obtain ⟨U,V,g,hb',hs⟩ := ih hh hu ha hw
      refine ⟨U,V,g,hb',hs.trans ?_⟩
      rw [ht,h.poly.height.slice_moveY]
    refine advance_corner hb hc' h.pos (by simp) (by simp) (by simp) ?_
    intro u t h₁ h₂ h₃
    refine corner hh hu ha hi hi' he hc hk hl hd test ?_ ?_ h₃
    · simp only [blend,dir_zero,mul_one]; omega
    · simp only [blend,dir_one]
      exact add_pos_of_pos_of_nonneg (mul_pos h₁ (by omega)) (mul_nonneg h₂.le (by omega))

end J2.MomentOrder
