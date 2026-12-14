module

public import J2.OneFortySeven.Scale
public import J2.OneFortySeven.Table

/-! # Both mixed faces of the actual polynomial pair give a common frame -/

@[expose] public section
noncomputable section
namespace J2.OneFortySeven
open Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {r e : ℕ} {z : K}

theorem reverse_bound {s k : ℕ} (h : Routed P Q H z r s 15 6 15 6 3 1 3 2 k ⟨15,3,[]⟩) :
    ∃ a : K, Bound (reverseDir 1 2) (shift a P) (↑(r*3:ℕ)) ∧
      Bound (reverseDir 1 2) (shift a Q) (↑(s*3:ℕ)) := by
  obtain ⟨F,a,G,p,j,w,hf,_,hm⟩ := h.reverse
  change _ ∈ marks 15 6 3 1 at hm
  rw [show marks 15 6 3 1 = [⟨1,2,3,3,[3]⟩,⟨1,2,3,0,[3,3]⟩,⟨1,2,3,0,[6]⟩] by
    decide +kernel] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Label.mk.injEq] at hm
  obtain ⟨rfl,rfl,rfl,-⟩ : p = 1 ∧ j = 2 ∧ w = 3 ∧ True := by tauto
  exact ⟨a,hf.first.bound,hf.second.bound⟩

theorem chart_bound (hp : Bound (mixed 3 1) P (↑(e*3:ℕ)))
    (hq : Bound (reverseDir 1 2) P (↑(e*3:ℕ))) (w : K) :
    Bound (dir 1 1) (centerFace (mixed 3 1) (↑(e*3:ℕ)) 1 w P) (↑(e*6:ℕ)) := by
  refine Bound.subst ?_ (bound_x _ _) (bound_center (by decide) w)
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  have hh := hq _ hn
  rw [reverseDir,wt_dir] at hh
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hn)),wt_mixed]
  norm_num at hh ⊢
  omega

variable [CharZero K] [IsAlgClosed K]

theorem frame (hr : r = 2 ∨ r = 3)
    (h : Routed P Q H z r 7 15 6 15 6 3 1 3 2 (r+2) ⟨15,3,[]⟩) :
    ∃ (U V : Plane K) (g J : K), Shape r g ∧ Frame r U V (mother r g) J := by
  obtain ⟨a,hp,hq⟩ := reverse_bound h
  have b := Opposite.shift_branch h.toBranch a
  obtain ⟨S,hs⟩ := b.col_clock
  have hn := pow_ne_zero 3 b.root_ne
  obtain ⟨g,t,hg,ht,he,hd,ho,hl⟩ := scale_mother hr hs b.col_degree
    (by have := b.col_zero; omega) b.col_order hn
  obtain ⟨U,V,path,hu,tie⟩ := b.col_chart.forced (a := 7-r) (b := 7)
    (by rcases hr with rfl|rfl <;> decide +kernel)
    (by rcases hr with rfl|rfl <;> decide) (by rcases hr with rfl|rfl <;> decide)
  obtain ⟨h₁,h₂⟩ := path.bounds (by intro n _ h'; rw [dir_zero,dir_one]; omega)
    (chart_bound b.leading_left.bound hp _) (chart_bound b.leading_right.bound hq _)
  have h₃ : Region r r U := ⟨h₁,by
    have hh := tie.first; rcases hr with rfl|rfl <;> exact hh⟩
  have h₄ : Region r 7 V := ⟨h₂,by
    have hh := tie.second; rcases hr with rfl|rfl <;> exact hh⟩
  obtain ⟨u,v,un,vn,he₁,he₂⟩ := b.powers
  have hf := path.border_eq.1.trans (centerFace_border b.leading_left.bound he₁ _)
  have hf' := path.border_eq.2.trans (centerFace_border b.leading_right.bound he₂ _)
  obtain ⟨J,hj,hj'⟩ := hu.equation
  rw [show (r+7)*3-2 = r*3+19 by omega] at hj'
  have hA := inv_ne_zero (mul_ne_zero un (pow_ne_zero r ht))
  have hB := inv_ne_zero (mul_ne_zero vn (pow_ne_zero 7 ht))
  exact ⟨_,_,g,_,hg,hr,h₃.dilate _ _ _,h₄.dilate _ _ _,border_mother un ht hf he,
    border_mother vn ht hf' he,hd,ho,hl,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hn) hj) (pow_ne_zero _ one_ne_zero),
    localJac_dilate hj' _ _ _ _⟩

end J2.OneFortySeven
