module

public import J2.Cover.Full
public import J2.Transfer.Swap
public import J2.Lower.Diagonal
public import J2.OneFortyFour.Transfer

/-! # Following the original Keller pair through admissible shears -/

@[expose] public section
noncomputable section
namespace J2.Cover
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {u v E n l : ℕ} {z : K}

def Original (u v E : ℕ) (P : Plane K) : Prop :=
  ∃ U V : Plane K, Keller U V ∧ Bound (mixed u v) U E ∧ P = reindex (mixed u v) E 1 U

theorem original (h : Keller P Q) (hp : Bound (mixed u v) P E) (hz : z ≠ 0) :
    Original u v E (C z*reindex (mixed u v) E 1 P) := by
  obtain ⟨J,hJ,hj⟩ := h
  exact ⟨C z*P,Q,⟨z*J,mul_ne_zero hz hJ,by rw [jac_C_mul_left,hj,map_mul]⟩,hp.C_mul z,
    (reindex_C_mul _ _ _ _ _).symm⟩

theorem Original.shift (h : Original u v E P) (he : l = u+v*n) (z : K) :
    Original u v E (subst (x K) (shiftY l z) P) := by
  obtain ⟨U,V,hk,hu,rfl⟩ := h
  have hx : reindex (mixed u v) (mixed u v 0) 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair]
  have hy : reindex (mixed u v) (mixed u v 1) 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair,monomial_pair]
  have hv : Bound (mixed u v) (shiftY n z) (mixed u v 1) :=
    bound_shiftY (by
      rw [mixed_zero,mixed_one,mul_neg]
      exact le_trans (neg_nonpos.mpr (by positivity)) (Int.natCast_nonneg u)) _
  have hg : Keller (x K) (shiftY n z) := ⟨1,one_ne_zero,by simp [shiftY,y,x,jac]⟩
  refine ⟨_,_,hg.comp hk,hu.subst (bound_x _ _) hv,?_⟩
  rw [hu.reindex_subst (bound_x _ _) hv hx,shiftY,shiftY,map_add,hy,
    show C z*x K^n = monomial (idx n 0) z by simp [monomial_pair],reindex_term,wt_mixed,
    idx_left,idx_right,mixed_one]
  rw [show ((u:ℤ)-((u:ℤ)*↑(0:ℕ)-v*n)).toNat = l by
    simp only [he,Nat.cast_zero,mul_zero,zero_sub,sub_neg_eq_add,← Nat.cast_mul,← Nat.cast_add,
      Int.toNat_natCast]]
  simp

theorem Original.grid (h : Original 8 3 E P) : Grid P 1 3 E := by
  obtain ⟨U,_,_,hu,rfl⟩ := h
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu _ hd)),wt_mixed]
  omega

theorem Original.bound (h : Original u v E P) : Bound (inward u 1) P (-(E:ℤ)) := by
  obtain ⟨U,_,_,hu,rfl⟩ := h
  simpa using original_bound hu (1:K)

theorem mixed_entry (h : Bound (mixed u v) P E) (hv : 0 < v) {m : Exponent}
    (hm : m ∈ P.support) :
    entry (reindex (mixed u v) E 1 P) ((E:ℤ)-wt (mixed u v) m).toNat (m 1) = P.coeff m := by
  rw [entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single_of_mem _ hm]
  · rw [reindex_monomial,coeff_monomial,ite_eq_left rfl]
  intro d hd hne
  rw [reindex_monomial,coeff_monomial,ite_eq_right]
  intro he
  obtain ⟨h₁,h₂⟩ := idx_eq_iff.mp he
  apply hne
  apply exp_ext _ h₂
  have hh := congrArg (fun n : ℕ => (n:ℤ)) h₁
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hd)),
    Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hm)),wt_mixed,wt_mixed,h₂] at hh
  exact Nat.cast_injective (R := ℤ)
    (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv.ne' : (v:ℤ) ≠ 0) (by omega))

theorem swap_mem (P : Plane K) (i j : ℕ) :
    idx j i ∈ (subst (y K) (x K) P).support ↔ idx i j ∈ P.support := by
  have he : entry (subst (y K) (x K) P) j i = entry P i j := by
    simpa using OneFortyFour.swap_entry P 1 1 j i
  rw [mem_support_iff,mem_support_iff,← entry,← entry,he]

theorem Original.no_unit [CharZero K] [IsAlgClosed K] {m : ℕ} (h : Original u v E P)
    (hl : u = l+v) (hv : 0 < v) (he : E < m*l)
    (ht : idx 0 m ∈ P.support) (hp : Level (dir 1 l) P m) (hr : PureRow (dir 1 l) P m z) :
    z = 0 := by
  obtain ⟨U,V,hk,hu,rfl⟩ := h
  subst u
  let a := (↑(m*l:ℕ):ℤ)-E
  have ha : 0 < a := by dsimp [a]; omega
  have hw (p : Exponent) (h₀ : p ∈ U.support) :
      wt (dir 1 l) (idx ((E:ℤ)-wt (mixed (↑(l+v:ℕ)) v) p).toNat (p 1)) =
        (E:ℤ)+v*wt (mixed 1 1) (idx (p 1) (p 0)) := by
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu _ h₀)),wt_mixed,
      wt_mixed,idx_left,idx_right,Nat.cast_add]
    ring
  let W := subst (y K) (x K) U
  have hb : Bound (mixed 1 1) W (a / v) := by
    intro p hp'
    obtain ⟨i,j,rfl⟩ : ∃ i j, p = idx j i := ⟨p 1,p 0,(idx_eta p).symm⟩
    have h₀ := (swap_mem U i j).mp hp'
    have hh := hp _ (mem_support_iff.mpr
      ((mixed_entry hu hv h₀).trans_ne (mem_support_iff.mp h₀)))
    rw [hw _ h₀,dir_one,← Nat.cast_mul,idx_left,idx_right] at hh
    apply (Int.le_ediv_iff_mul_le (by omega : (0:ℤ) < v)).mpr
    rw [mul_comm]
    dsimp only [a]
    omega
  have lift (p : Exponent) (hp' : p ∈ (face (dir 1 l) (m*dir 1 l 1)
      (reindex (mixed (↑(l+v:ℕ)) v) E 1 U)).support) :
      ∃ q ∈ (face (mixed 1 1) (a / v) W).support, q 0 = p 1 ∧ a = (a / v)*v := by
    obtain ⟨hp',he'⟩ := mem_face_iff.mp hp'
    obtain ⟨d,hd,rfl⟩ := reindex_hit hp'
    rw [hw _ hd,dir_one,← Nat.cast_mul] at he'
    have hh : a = wt (mixed 1 1) (idx (d 1) (d 0))*v := by
      rw [mul_comm]; unfold a; omega
    refine ⟨_,mem_face_iff.mpr ⟨?_,by rw [hh,Int.mul_ediv_cancel _ (by omega : (v:ℤ) ≠ 0)]⟩,
      by rw [idx_left,idx_right],by rw [hh,Int.mul_ediv_cancel _ (by omega : (v:ℤ) ≠ 0)]⟩
    exact (swap_mem U (d 0) (d 1)).mpr (by rwa [idx_eta])
  obtain ⟨p,hp',he',hdv⟩ := lift (idx 0 m) (mem_face_iff.mpr ⟨ht,by simp [wt_idx]⟩)
  rw [idx_right] at he'
  have pos : 0 < a / v :=
    pos_of_mul_pos_left (by rw [← hdv]; exact ha) (Int.natCast_nonneg _)
  have hm : 0 < m := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt he)
  by_contra hz
  obtain ⟨c,hc,hr⟩ := hr
  have hn := coeff_second_power hz hm hc
  rw [← hr,faceCol] at hn
  obtain ⟨d,hd,hy⟩ := profile_hit (i := 1) hn
  obtain ⟨q,hq,hq',_⟩ := lift d hd
  have ks : Keller (y K) (x K) := ⟨-1,by simp,by simp [jac,x,y]⟩
  exact (ks.comp hk).no_diagonal ⟨hb,MvPolynomial.support_nonempty.mp ⟨p,hp'⟩⟩ pos
    ⟨_,hp',_,hq,fun hne => by rw [hne] at he'; omega⟩

end J2.Cover
