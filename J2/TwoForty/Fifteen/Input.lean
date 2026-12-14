module

public import J2.TwoForty.Fifteen.Directions

/-! # Simplifying both rows while preserving the selected sector -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r i e k : ℕ} {z : K}

open Poles in
theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 80 2 3 60 20 4 1 20 3 15) :
    ∃ (s : Coords K) (F G : Plane K) (J : K) (r : ℕ), J ≠ 0 ∧
      F = s.pulled 40 P ∧ G = s.pulled 60 Q ∧ Sector r 2 F ∧ Sector r 3 G ∧
      Bound (dir 1 1) F 40 ∧ Bound (dir 1 1) G 60 ∧
      entry F 0 30 ≠ 0 ∧ entry G 0 45 ≠ 0 ∧
      jac (rev 40 F) (rev 60 G) = C J*x K^1 := by
  obtain ⟨A,B,hm,ht,hp,hq,hdeg⟩ := h.column_input (γ := 5) rfl rfl
  obtain ⟨U,V,path,g,w,r,hU,hV⟩ := resolve ht
  have hu : Level (dir 1 5) U 40 :=
    (path.bounds (w := dir 1 5) (by intro i _ hi; rw [dir_zero,dir_one]; omega) hp hq).1
  have hv := hu.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) w)
  have hm' := (hm.path path).shift w (by decide : 0 < 1)
  have g' := g.move (by decide : 0 < 1) w
  obtain ⟨J,hJ,hj⟩ := g'.equation
  have h₁ : Upper 40 60 1 3 (subst (x K) (shiftY 1 w) U) (subst (x K) (shiftY 1 w) V)
      (border (subst (x K) (shiftY 1 w) U)) (border (subst (x K) (shiftY 1 w) V)) J := by
    refine ⟨rfl,rfl,g'.first.ne,g'.second.ne,by decide,by decide,?_,?_,by decide,by decide,?_,hJ,hj⟩
    · rw [border_shear _ (by decide : 0 < 1),path.border_eq.1,hdeg]
    · apply not_full_of_order g'.first.ne (z := 0)
      · rw [row_order_zero,g'.first.ord]; decide
      · rw [row_order_zero,g'.first.ord,border_shear _ (by decide : 0 < 1),path.border_eq.1,hdeg]; decide
    · norm_num; intros; omega
  obtain ⟨F,G,⟨⟨p,hn,he,hg⟩,hF,hG⟩,hr,_,_,hh,hi⟩ := h₁.lower_preserving
    (fun X Y => Moved (reindex (mixed 4 1) 40 1 P) (reindex (mixed 4 1) 60 1 Q) X Y ∧ Sector r 2 X ∧ Sector r 3 Y)
    (fun z hi ⟨h₁,h₂,h₃⟩ => ⟨h₁.shift z (by omega),h₂.shift z hi,h₃.shift z hi⟩)
    ⟨hm',hU,hV⟩ (k := 5) (by decide) hv
    (by intro i hi; rw [inward_zero,inward_one]; omega) hU.deep hV.deep
  obtain ⟨s,hshift⟩ := Coords.choose p hn
  rw [hshift] at he hg
  refine ⟨s,F,G,J,r,hr.jn,he,hg,hF,hG,hh,hi,?_,?_,reverse_source hh hi hr.equation (by decide)⟩
  · rw [entry,← border_coeff,hr.first,border_coeff]
    exact mem_support_iff.mp g'.first.mem
  · rw [entry,← border_coeff,hr.second,border_coeff]
    exact mem_support_iff.mp g'.second.mem

end J2.TwoForty.Fifteen
