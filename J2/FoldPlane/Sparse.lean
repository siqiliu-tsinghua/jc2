module

public import J2.FoldPlane.Degree

/-! # Keeping the lower support inequalities during the simultaneous variation -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}

structure Sparse (P Q W : Plane K) : Prop where
  p : ∀ k m, m ≤ 6 → tab P k m ≠ 0 → m ≤ 6*k ∧ 5*k ≤ 32+m
  q : ∀ k m, m ≤ 6 → tab Q k m ≠ 0 → m ≤ 6*k ∧ 5*k ≤ 48+m
  w : ∀ k m, m ≤ 6 → tab W k m ≠ 0 → 5*k ≤ 72+m
  zero : tab W 2 2 = 0

theorem sparse {F G R : Plane K}
    (hp : tab P = read 32 F) (hq : tab Q = read 48 G)
    (hw : tab W = FiveTable.companion R) (hz : read 96 R 8 8 = 0) : Sparse P Q W := by
  constructor
  · intro k m _ hn
    rw [hp] at hn
    have := of_read hn
    unfold At at this
    omega
  · intro k m _ hn
    rw [hq] at hn
    have := of_read hn
    unfold At at this
    omega
  · intro k m _ hn
    rw [hw,FiveTable.companion,Fold.drop] at hn
    have := of_read hn
    unfold At at this
    omega
  rw [hw,FiveTable.companion,Fold.drop]
  exact hz

theorem Sparse.p_degree (h : Sparse P Q W) (i : ℕ) (hi : i < 3) :
    (coeffX P i).natDegree ≤ 6 :=
  row_width fun k hk => not_ne_iff.mp fun hh => by have := h.p k i (by omega) hh; omega

theorem Sparse.w_degree (h : Sparse P Q W) (i : ℕ) (hi : i < 3) :
    (coeffX W i).natDegree ≤ 14 :=
  row_width fun k hk => not_ne_iff.mp fun hh => by have := h.w k i (by omega) hh; omega

theorem moved {F G Z : Plane K} (h : Agree 7 F (G+step z*Z)) (hm : m ≤ 6)
    (hn : tab F k m ≠ 0) :
    tab G k m ≠ 0 ∨ (4 ≤ m ∧ 4 ≤ k ∧ tab Z (k-4) (m-4) ≠ 0) := by
  change entry F m k ≠ 0 at hn
  rw [h.entry_eq (by omega),entry_add,← tab,← tab,
    show step z*Z = launch 4 z Z by rfl,tab_launch] at hn
  by_cases hg : tab G k m = 0
  · rw [hg,zero_add] at hn
    split at hn
    · rename_i hh
      exact Or.inr ⟨hh.2,hh.1,right_ne_zero_of_mul hn⟩
    contradiction
  exact Or.inl hg

theorem Shift.sparse (h : Shift P Q W A M N U V E z J)
    (hs : Sparse P Q W) (hw : Agree 3 W (A^2*M))
    (ha : Width A 3) (hd : (border A).natDegree = 3) : Sparse U V E := by
  have hp (k m : ℕ) (hm : m ≤ 6) (hn : tab U k m ≠ 0) : m ≤ 6*k ∧ 5*k ≤ 32+m := by
    rcases moved h.first_low hm hn with hh|⟨hm',hk,hz⟩
    · exact hs.p _ _ hm hh
    have he := le_of_not_gt fun hh => hz (ha.number 2 _ _ hh)
    omega
  have hq (k m : ℕ) (hm : m ≤ 6) (hn : tab V k m ≠ 0) : m ≤ 6*k ∧ 5*k ≤ 48+m := by
    rcases moved h.second_low hm hn with hh|⟨hm',hk,hz⟩
    · exact hs.q _ _ hm hh
    have he := le_of_not_gt fun hh => hz ((ha.pow 2).number 3 _ _ hh)
    omega
  obtain ⟨t,ht⟩ := h.companion
  refine ⟨hp,hq,?_,?_⟩
  · intro k m hm hn
    rw [ht,tab,entry_add,← tab,← tab,tab_launch] at hn
    by_cases hh : 6 ≤ k ∧ 6 ≤ m ∧ tab V (k-6) (m-6) ≠ 0
    · have hv := hq _ _ (by omega : m-6 ≤ 6) hh.2.2
      omega
    have he : tab (W+step z*(2*(A*M))) k m ≠ 0 := by
      intro hh'
      rw [hh',zero_add] at hn
      split at hn
      · rename_i hx
        exact hh ⟨hx.1,hx.2,right_ne_zero_of_mul hn⟩
      contradiction
    rcases moved (Agree.refl _) hm he with hh|⟨hm',hk,hz⟩
    · exact hs.w _ _ hm hh
    rw [sq,mul_assoc] at hw
    have hg := quotient_width (r := 3) (s := 11) hw hs.w_degree ha hd
      (Polynomial.ne_zero_of_natDegree_gt (show 0 < (border A).natDegree by omega))
      (m-4) (by omega)
    have hl : k-4 ≤ 11 := by
      by_contra! he
      rw [tab,show (2:Plane K) = C 2 by rw [map_ofNat],entry_scale,← coeffX_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt he),mul_zero] at hz
      contradiction
    omega
  rw [ht,tab,entry_add,entry_add,← tab,← tab,← tab,show step z*(2*(A*M)) =
    launch 4 z (2*(A*M)) by rfl,tab_launch,tab_launch,hs.zero]
  norm_num

end J2.FoldPlane
