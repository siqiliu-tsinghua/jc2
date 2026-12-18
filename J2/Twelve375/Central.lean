module

public import J2.Twelve375.Swap

/-! # The zero of the central edge polynomial -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

def edgeValue (P : Plane K) (k : ℕ) (a : K) :=
  subst 1 (C a) (face (dir 1 2) (↑(4*k:ℕ)) P)

theorem initial_eval {N : ℤ} (hn : N = -(i:ℤ)) (h : entry P i 0 = 0) :
    subst 1 0 (face (inward 2 1) N P) = 0 := by
  rw [P.as_sum,map_sum,map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [face_monomial]
  split_ifs with hw
  · have hh : d 1 ≠ 0 := by
      intro he
      rw [wt_inward] at hw
      have hv : d = idx i 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right,he])
      rw [hv] at hd
      exact mem_support_iff.mp hd h
    simp [monomial_pair,hh]
  rw [map_zero]

theorem Jet.first (t : Jet K) :
    face (inward 2 1) (inward 2 1 1) t.liftY = y K+C t.a*x K^2 := by
  let w := inward 2 1
  have hx := bound_x K w
  have he (m : ℕ) (hm : 2 < m) : face w (w 1) (x K^m) = 0 :=
    (hx.pow _).face_zero (by simp [w]; omega)
  have hv : face w (w 1) (x K^2) = x K^2 :=
    (hx.face_pow 2).trans (congrArg (·^2)
      (show face w (w 0) (x K) = x K from (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same))
  have hy : face w (w 1) (y K) = y K := (isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same
  change face w (w 1) t.liftY = _
  simp only [liftY,map_add,face_C_mul,he _ (by decide : 2 < 3),he _ (by decide : 2 < 4),
    he _ (by decide : 2 < 5),he _ (by decide : 2 < 6),hv,hy,mul_zero,add_zero]

theorem Window.floor_zero (h : Window P k z) (hk : 0 < k) (t : Jet K) :
    subst 1 (C (-t.a)) (face (inward 2 1) (-↑(2*k:ℕ)) (t.flipped k P)) = 0 := by
  change subst 1 (C (-t.a)) (face (inward 2 1) (-↑(2*k:ℕ))
    (subst (x K) t.liftY (raw k P))) = 0
  rw [h.raw_bound.face_subst (bound_x K _) t.shifted,t.first,show
    face (inward 2 1) (inward 2 1 0) (x K) = x K from
      (isWeightedHomogeneous_X K (inward 2 1) 0).weightedHomogeneousComponent_same]
  rw [subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_neg,one_pow,mul_one,neg_add_cancel]
  exact initial_eval rfl (h.raw_zero hk)

theorem edge_turn (h : Bound ordinary P (↑(3*k:ℕ))) (a : K) :
    edgeValue (turn (↑(3*k:ℕ)) P) k a =
      C a^k*subst 1 (C a) (face (inward 2 1) (-↑(2*k:ℕ)) P) := by
  rw [edgeValue,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := h _ hd
  rw [wt_ordinary,degree_pair] at ht
  rw [turn_monomial,face_monomial,face_monomial,wt_dir,idx_left,idx_right,wt_ordinary,degree_pair,wt_inward]
  split_ifs with he hh
  · rw [monomial_pair,monomial_pair,idx_right,
      show ((↑(3*k:ℕ):ℤ)-↑(d 0+d 1:ℕ)).toNat = k+d 1 by omega]
    simp only [map_mul,map_pow,subst_C,subst_x,subst_y,one_pow,one_mul,pow_add]
    ring
  · omega
  · omega
  simp

theorem Window.edge_zero (h : Window P k z) (hk : 0 < k) (t : Jet K)
    (hb : Bound ordinary (t.flipped k P) (↑(3*k:ℕ))) :
    edgeValue (t.out k P) k (-t.a) = 0 := by
  rw [Jet.out,edge_turn hb,h.floor_zero hk,mul_zero]

theorem Window.central_zero (h : Window P k z) (hk : 0 < k) (t : Jet K)
    (hb : Bound ordinary (t.flipped k P) (↑(3*k:ℕ))) (he : -t.a = 0) :
    entry (t.out k P) (2*k) k = 0 := by
  by_contra hn
  obtain ⟨d,hd,hh⟩ := turn_hit (mem_support_iff.mpr hn)
  have hv := hb _ hd
  rw [wt_ordinary,degree_pair] at hv
  rw [idx_eq_iff,wt_ordinary,degree_pair] at hh
  have hu : d = idx (2*k) 0 := exp_ext (by rw [idx_left,hh.1]) (by rw [idx_right]; omega)
  rw [hu] at hd
  apply mem_support_iff.mp hd
  have hw : wt (inward 2 1) (idx (2*k) 0) = -↑(2*k:ℕ) := by rw [wt_inward,idx_left,idx_right]; omega
  change entry (subst (x K) t.liftY (raw k P)) (2*k) 0 = 0
  rw [← entry_face hw,h.raw_bound.face_subst (bound_x K _) t.shifted,t.first,show
    face (inward 2 1) (inward 2 1 0) (x K) = x K from
      (isWeightedHomogeneous_X K (inward 2 1) 0).weightedHomogeneousComponent_same,
    neg_eq_zero.mp he,map_zero,zero_mul,add_zero,subst_id,entry_face hw]
  exact h.raw_zero hk

end J2.Twelve375
