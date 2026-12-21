module

public import J2.ThreeNinetyOne.Eleven.Combine

/-! # Retaining the first five coefficients of the light arc -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue Poles TwoTen.Ten

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j : ℕ}

/-- The original light point is translated only by powers of order at most four.
The missing fifth translation is needed in addition to its constant term. -/
def Anchored (β : K) (P Q : Plane K) : Prop :=
  ∃ t : K[X], t.coeff 0 = -β ∧ t.natDegree ≤ 4 ∧ Light 24 P t ∧ Light 30 Q t

theorem anchored_stable (β : K) : Stable (Anchored β) 4 := by
  rintro U V n ⟨t,ht,hd,h₁,h₂⟩ hn hl c
  refine ⟨t-C c*X^n,?_,?_,h₁.shift c,h₂.shift c⟩
  · rw [coeff_sub,coeff_C_mul_X_pow,ite_eq_right hn.ne,sub_zero,ht]
  exact (natDegree_sub_le _ _).trans (max_le hd
    ((natDegree_C_mul_le _ _).trans (by rwa [natDegree_X_pow])))

open MvPolynomial in
theorem change_origin {m : ℕ} (hp : Bound (J2.mixed 6 1) P m) (a c : K) :
    subst (x K) (shiftY 6 c) (MvPolynomial.C a*reindex (J2.mixed 6 1) m 1 P) =
    MvPolynomial.C a*reindex (J2.mixed 6 1) m 1 (Opposite.shift c P) := by
  have hx : reindex (J2.mixed 6 1) (J2.mixed 6 1 0) 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair]
  have hy : reindex (J2.mixed 6 1) (J2.mixed 6 1 1) 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair,monomial_pair]
  rw [Opposite.shift,hp.reindex_subst (bound_x _ _) (bound_center (by decide) c) hx,
    map_mul,subst_C,map_add,hy,shiftY,show MvPolynomial.C c = monomial (idx 0 0) c by
      simp [monomial_pair],reindex_term]
  norm_num [wt_idx,mixed_one,monomial_pair]

theorem four_bound {p k w : ℕ} {a : K} (he : Opposite.Edge P Q H 4 5 66 12 p k w c)
    (hk : 2*p ≤ k) (hp : Bound (axis 1) P 48) (hb : Bound (J2.mixed 6 1) P 24) :
    Level (dir 1 4) (MvPolynomial.C a*reindex (J2.mixed 6 1) 24 1 (Opposite.shift c P)) 48 := by
  apply Bound.C_mul
  have hy : Bound (axis 1) (Opposite.shift c P) 48 :=
    hp.subst (bound_x _ _) (bound_center (by decide) c)
  have hm : Bound (J2.mixed 6 1) (Opposite.shift c P) 24 :=
    hb.subst (bound_x _ _) (bound_center (by decide) c)
  intro d hd
  obtain ⟨t,ht,rfl⟩ := reindex_hit hd
  have hh := he.first.bound _ ht
  have hv := hy _ ht
  have h₁ := he.weight
  have h₂ : (2:ℤ)*p ≤ k := by exact_mod_cast hk
  rw [wt_axis] at hv
  rw [Opposite.reverseDir,wt_dir] at hh
  have h₃ : (t 0:ℤ) ≤ 168+2*t 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < p by exact_mod_cast he.pp)
    have h₄ : 0 ≤ 48-(t 1:ℤ) := by omega
    push_cast at hh h₁
    linear_combination hh + 4*h₁ + (48-(t 1:ℤ))*h₂
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hm _ ht)),wt_mixed]
  norm_num
  omega

variable [CharZero K] [IsAlgClosed K]

theorem four_input (g : Routed P Q H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩) :
    ∃ (U V R : Plane K) (β J : K), Input U V R β J ∧
      Level (dir 1 4) U 48 ∧ Anchored β U V := by
  obtain ⟨F,c,G,p,k,w,he,_,hm⟩ := g.reverse
  have hp : 2*p ≤ k := by
    have h : (Opposite.marks 66 12 6 1).all (fun l => 2*l.p ≤ l.k) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h _ hm)
  have h := g.toBranch
  obtain ⟨u,v,R,J,data⟩ := Cover.full_coordinates h (γ := 7) rfl rfl
  obtain ⟨β,hβ,ht,_⟩ := Cover.orbit h
  have eq := two_roots (a := 1) (b := 11) data.monic hβ data.degree
    (by have := Cover.positive_zero h; omega) (ht β rfl)
  have hi := (data.shear (l := 6) (by decide) (by decide) c).translate β
  rw [eq,pow_one,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_comm (X+C β)] at hi
  erw [change_origin h.leading_left.bound u c,change_origin h.leading_right.bound v c] at hi
  have hu := light_center (Cover.original_bound
    (h.leading_left.bound.subst (bound_x _ _) (bound_center (by decide) c)) u) β
  have hv := light_center (Cover.original_bound
    (h.leading_right.bound.subst (bound_x _ _) (bound_center (by decide) c)) v) β
  have hh := four_bound (a := u) he hp (g.minimal.horizontal g.centered.left).bound
    h.leading_left.bound
  exact ⟨_,_,_,_,_,⟨hi,hβ,_,by simp,hu,hv⟩,
    hh.subst (bound_x _ _) (bound_center (by decide) β),
    _,by simp,by simp,hu,hv⟩

theorem anchored_boxes (g : Routed P Q H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩) :
    ∃ (U V W : Plane K) (β J δ : K), Input U V W β J ∧ Box U 24 4 δ ∧ Box V 30 5 δ ∧ Anchored β U V := by
  obtain ⟨U,V,W,β,J,h,hp,hf⟩ := four_input g
  obtain ⟨A,B,R,h',⟨δ,ha,h₁,h₂⟩|⟨hl,a,ho⟩⟩ :=
    h.split_from hf (anchored_stable β) (by decide) (by decide) hp
  · exact ⟨A,B,R,β,J,δ,h',h₁,h₂,ha⟩
  exact (h'.no_signal (h'.signal hl ho)).elim

end J2.ThreeNinetyOne.Eleven
