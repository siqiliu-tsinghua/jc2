module

public import J2.Eighteen.Directions

/-! # The three positive slopes after a common translation -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue Cluster MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q H U V F G : Plane K} {r p i : ℕ} {z : K}

/-- Keep the original two polynomials and the selected pair of support bounds. -/
def Mark (F G : Plane K) (r p : ℕ) (P Q : Plane K) :=
  Moved F G P Q ∧ Sector r p 2 P ∧ Sector r p 3 Q ∧ (p = 3 → entry P 46 0 ≠ 0)

theorem Mark.shift (z : K) (hi : 1 < i) (_ : i ≤ 5) (h : Mark F G r p P Q) :
    Mark F G r p (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) := by
  refine ⟨h.1.shift z (by omega),h.2.1.shift z hi,h.2.2.1.shift z hi,?_⟩
  rintro rfl
  have hx := bound_x K (inward 4 3)
  have hl : (i:ℤ)*inward 4 3 0 < inward 4 3 1 := by
    rw [inward_zero,inward_one]; omega
  have hy := bound_shiftY hl.le z
  have ht : wt (inward 4 3) (idx 46 0) = -(((72:ℤ)-(3:ℕ))*(2:ℕ)) := by
    rw [wt_inward,idx_left,idx_right]; decide
  have hf : face (inward 4 3) (inward 4 3 1) (shiftY i z) = y K := by
    rw [shiftY,map_add,(isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,
      ((hx.pow i).C_mul z).face_zero hl,add_zero]
  rw [← entry_face ht,h.2.1.deep.face_subst hx hy,hf,
    (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,subst_id,entry_face ht]
  exact h.2.2.2 rfl

variable [CharZero K] [IsAlgClosed K]

theorem axis_lower (h : Frame P Q) (hm : Moved F G P Q) (t : Tie P Q 2 3 18 1 1)
    (u : Cut 2 3 24 3 18 1 1 6 2) (s : Split P Q H 2 3 18 1 1)
    (hz : (col H).rootMultiplicity z = 17) : Frame.Lower (Mark F G 0 1) := by
  obtain ⟨h₁,h₂⟩ := axis_sector h.chart t u s hz
  refine (h.shift z (i := 1) (by decide) (by decide)).lower ?_ _
    ⟨hm.shift z (by decide),h₁,h₂,by simp⟩ Mark.shift
  intro hv
  apply integral h.chart t u s hz
  simpa [subst_subst,shiftY] using hv.shift (by decide) (by decide : 0 < 1) (-z)

open Opposite

theorem lower (h : Frame P Q) (hm : Moved F G P Q) :
    ∃ r p, Frame.Lower (Mark F G r p) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hn⟩⟩ := h.chart.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hn
  rw [choices] at hL
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hL
  have h' := h.along path
  have hm' := hm.path path
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
    ⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,_⟩
  · exact ⟨0,1,axis_lower h' hm' t u s h₀⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 17 ∈ masses L by simp [hl])
    exact ⟨0,1,axis_lower h' hm' t u s hx⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 17 ∈ masses L by simp [hl])
    exact ⟨0,1,axis_lower h' hm' t u s hx⟩
  · obtain ⟨x,hx,hx'⟩ := Cluster.realize (s.col_ne t.bp) ho (show 9 ∈ masses L by simp [hl])
    exact (half g t u s hx hx' h'.reverse).elim
  · rw [h₀] at ho
    obtain ⟨h₁,h₂,ht⟩ := quarter_sector g t u s h₀
    exact ⟨1,3,h'.swap_lower (quarter g t u s ho hl) _
      ⟨hm',h₁,h₂,fun _ => ht⟩ Mark.shift⟩
  obtain ⟨h₁,h₂⟩ := last_sector g t u s h₀
  exact ⟨4,1,h'.lower (thirteen g t u s h₀) _ ⟨hm',h₁,h₂,by simp⟩ Mark.shift⟩

open Poles in
theorem coordinates (h : Branch P Q H z 96 2 3 72 24 4 1 24 3 18) :
    ∃ (s : Coords K) (A B F G : Plane K) (J : K) (r p : ℕ), J ≠ 0 ∧
      Bound (mixed 4 1) A 48 ∧ Bound (mixed 4 1) B 72 ∧
      F = s.pulled 48 A ∧ G = s.pulled 72 B ∧ Sector r p 2 F ∧ Sector r p 3 G ∧
      (p = 3 → entry F 46 0 ≠ 0) ∧
      Bound (dir 1 1) F 48 ∧ Bound (dir 1 1) G 72 ∧
      entry F 0 36 ≠ 0 ∧ entry G 0 54 ≠ 0 ∧
      jac (rev 48 F) (rev 72 G) = C J*x K^1 := by
  obtain ⟨A,B,U,V,ha,hb,hm,hg⟩ := input h
  obtain ⟨r,p,F,G,g,⟨⟨q,hq,he,hf⟩,hF,hG,hn⟩,hu,hv⟩ := lower hg hm
  obtain ⟨s,hshift⟩ := Coords.choose q hq
  rw [hshift] at he hf
  obtain ⟨J,hJ,hj⟩ := g.chart.equation
  refine ⟨s,A,B,F,G,J,r,p,hJ,ha,hb,he,hf,hF,hG,hn,hu,hv,mem_support_iff.mp g.chart.first.mem,
    mem_support_iff.mp g.chart.second.mem,?_⟩
  exact reverse_source (E := 48) (F := 72) (L := 1) hu hv hj (by decide)

end J2.Eighteen
