module

public import J2.TwoTwentyFour.Seventh.Turn

/-! # A centered sextic with a linear, a cubic and a quintic remainder -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial Twisted

variable {K : Type*} [Field K] {P Q S : Plane K} {z : K} {h B d e : Polynomial K}

theorem quad (hp : Bound (dir 1 2) P 5) :
    P = along (slice P 2)*y K^2 + along (slice P 1)*y K + along (slice P 0) := by
  have hb : Bound (axis 1) P 2 := by
    intro m hm
    have := hp m hm
    rw [wt_dir] at this
    rw [wt_axis]
    omega
  apply slice_ext
  intro j
  rw [slice_add,slice_add,slice_along_term,← pow_one (y K),slice_along_term,slice_along]
  match j with
  | 0 | 1 | 2 => simp
  | j+3 => rw [hb.slice_zero (by omega)]; simp

theorem inverted (hs : Bound (dir 1 2) S 4) (hz : z ≠ 0) (he : border S = X*(X-C z)) :
    ∃ b c : Polynomial K, b.natDegree = 2 ∧ c.natDegree < 4 ∧
      turn 4 S = y K^2 + along b*y K + along c := by
  have hh := hs.invert_level
  change Bound (dir 1 2) (turn 4 S) 4 at hh
  have h₂ : slice (turn 4 S) 2 = 1 := by
    have ht : Bound (dir 1 2) (turn 4 S) (↑(2:ℕ)*2) := hh
    rw [ht.slice_corner,border_coeff,← entry,turn,hs.reindex_entry (i := 0) (by decide),entry,
      ← border_coeff,he]
    simp [mul_sub,← sq]
  refine ⟨slice (turn 4 S) 1,slice (turn 4 S) 0,?_,?_,?_⟩
  · refine natDegree_eq_of_le_of_coeff_ne_zero (hh.slice_degree (by decide)) ?_
    rw [slice_coeff,turn,hs.reindex_entry (i := 0) (by decide),entry,← border_coeff,he]
    simpa using hz
  · have hl := hh.slice_degree (j := 0) (n := 4) (by decide)
    apply lt_of_le_of_ne hl
    intro ht
    have hn : slice (turn 4 S) 0 ≠ 0 := fun h => by rw [h,natDegree_zero] at ht; contradiction
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree,ht,slice_coeff,turn,hs.reindex_entry (i := 0) (by decide),entry,
      ← border_coeff,he]
    simp
  · conv_lhs => rw [quad (hh.mono (by decide))]
    rw [h₂,map_one,one_mul]

def sextic (h B d e : Polynomial K) :=
  let U := y K^2 + along h
  U^3 + along B*U + along d*y K + along e

structure Centered (P Q : Plane K) (h B d e : Polynomial K) : Prop where
  dh : h.natDegree = 4
  db : B.natDegree ≤ 1
  dd : d.natDegree ≤ 3
  de : e.natDegree ≤ 5
  form : P = sextic h B d e
  monic : MonicY Q 8
  source : ∃ a : K, a ≠ 0 ∧ TopSource P Q a
  origin : ∃ m : Polynomial K, m.natDegree = 2 ∧ (slice (moveBy (-m) P) 0).natDegree ≤ 3

theorem remainder (hp : Bound (dir 1 2) P 5) (hh : h.natDegree = 4) :
    ∃ B d e : Polynomial K, B.natDegree ≤ 1 ∧ d.natDegree ≤ 3 ∧ e.natDegree ≤ 5 ∧
    (y K^2+along h)^3 + P = sextic h B d e := by
  have hB : (slice P 2).natDegree ≤ 1 := hp.slice_degree (by decide)
  refine ⟨slice P 2,slice P 1,slice P 0-slice P 2*h,hB,hp.slice_degree (by decide),?_,?_⟩
  · exact (natDegree_sub_le ..).trans (max_le (hp.slice_degree (by decide))
      (natDegree_mul_le.trans (by omega)))
  · conv_lhs => rhs; rw [quad hp]
    simp only [sextic,map_sub,map_mul]
    ring

variable [CharZero K] [IsAlgClosed K]

theorem center (h : Normal P Q) : ∃ U V h B d e, Centered (K := K) U V h B d e := by
  obtain ⟨S,z,hz,he,hs,hd⟩ := lift h
  obtain ⟨b,c,hb,hc,hf⟩ := inverted hs hz he
  let m := C (2:K)⁻¹*b
  have hm : m.natDegree = 2 := by unfold m; rw [natDegree_C_mul (by norm_num),hb]
  have h₁ : b = 2*m := by
    have hn : 2*C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    change b = 2*(C (2:K)⁻¹*b)
    rw [← mul_assoc,hn,one_mul]
  have h₂ : (c-m^2).natDegree = 4 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_pow,hm]; exact hc),
      natDegree_pow,hm]
  have h₃ : moveBy m (turn 4 S) = y K^2 + along (c-m^2) := by
    rw [hf,h₁,moveBy,map_add,map_add,map_pow,map_mul,subst_along,subst_along,subst_y,
      moveY,map_sub,map_pow,map_mul along 2 m,map_ofNat]
    ring
  have h₄ : Bound (dir 1 2) (turn 12 P-(turn 4 S)^3) 5 := by
    have hh : Bound (dir 1 2) (P-S^3) 12 := h.left.high.sub (hs.pow 3)
    have ht : turn 12 P-(turn 4 S)^3 = turn 12 (P-S^3) := by
      rw [turn,turn,turn,map_sub,← hs.reindex_pow]
      rfl
    rw [ht]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := reindex_hit hi
    have hl := x_order_le hd hj
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hh _ hj)),wt_dir]
    omega
  have h₅ : Bound (dir 1 2) (moveBy m (turn 12 P)-(y K^2+along (c-m^2))^3) 5 := by
    rw [← h₃,← map_pow,← map_sub]
    exact h₄.subst (bound_x _ _) ((bound_y _ _).sub (along_degree hm.le _))
  obtain ⟨B,d,e,db,dd,de,hg⟩ := remainder h₅ h₂
  obtain ⟨a,ha,ht⟩ := source h
  exact ⟨moveBy m (turn 12 P),moveBy m (turn 16 Q),_,_,_,_,h₂,db,dd,de,
    by rw [add_sub_cancel] at hg; exact hg,monic_move (h.q.invert (δ := 2) h.right.high) m,
    ⟨a,ha,ht.move m⟩,m,hm,by
      have hi : moveBy (-m) (moveBy m (turn 12 P)) = turn 12 P := by
        simp only [moveBy,moveY,subst_subst,subst_x,map_sub,subst_y,subst_along,map_neg,
          sub_neg_eq_add,add_sub_cancel_right,subst_id]
      rw [hi]
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i h₀
      rw [slice_coeff]
      by_contra hh
      obtain ⟨j,hj,hj'⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hh)
      rw [idx_eq_iff] at hj'
      have hu := h.left.low _ hj
      have hv := h.left.high _ hj
      rw [wt_inward] at hu
      rw [wt_dir] at hv
      rw [wt_dir] at hj'
      omega⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Centered.geometry (g : Centered P Q h B d e) :
    ∃ m : Polynomial K, m.natDegree = 2 ∧ (h+m^2).natDegree ≤ 1 ∧ (e+m*d).natDegree ≤ 3 := by
  obtain ⟨m,hm,hl⟩ := g.origin
  have hy : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
  have he : slice (moveBy (-m) P) 0 = (h+m^2)^3 + B*(h+m^2) + (e+m*d) := by
    rw [g.form,sextic]
    simp only [moveBy,moveY,map_add,map_mul,map_pow,subst_along,subst_y,map_neg,sub_neg_eq_add]
    simp only [pow_succ _ 2,sq,slice_add,slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      Nat.sub_zero,slice_along,ite_true,hy,zero_add]
    ring
  rw [he] at hl
  have hn := (natDegree_add_le h (m^2)).trans (max_le g.dh.le (by rw [natDegree_pow,hm]))
  have hb := natDegree_mul_le (p := B) (q := h+m^2)
  have hd : (e+m*d).natDegree ≤ 5 := (natDegree_add_le ..).trans
    (max_le g.de (natDegree_mul_le.trans ((Nat.add_le_add hm.le g.dd).trans (by decide))))
  have hu : (h+m^2).natDegree ≤ 1 := by
    have ht := (natDegree_sub_le ((h+m^2)^3+B*(h+m^2)+(e+m*d)) (e+m*d)).trans
      (max_le_max hl hd)
    rw [add_sub_cancel_right] at ht
    have hv := (natDegree_sub_le ((h+m^2)^3+B*(h+m^2)) (B*(h+m^2))).trans (max_le_max ht hb)
    rw [add_sub_cancel_right,natDegree_pow] at hv
    have := g.db
    omega
  refine ⟨m,hm,hu,?_⟩
  have hv := natDegree_add_le ((h+m^2)^3) (B*(h+m^2))
  rw [natDegree_pow] at hv
  have ht := (natDegree_sub_le ((h+m^2)^3+B*(h+m^2)+(e+m*d)) ((h+m^2)^3+B*(h+m^2))).trans
    (max_le_max hl hv)
  rw [add_sub_cancel_left] at ht
  have := g.db
  omega

end J2.TwoTwentyFour.Seventh
