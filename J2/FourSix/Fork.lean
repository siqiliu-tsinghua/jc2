module

public import J2.Approx.PowerZoom
public import J2.OneFifty.Heavy
public import J2.Sixfold.Split
public import J2.Cluster.Normalized
public import J2.Poles.NestedSplit

/-! # Two triple children impose simultaneous orders on the square error -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H S : Plane K} {z w v : K} {f : K[X]} {q : ℕ}

/-- One of the four centers, after the translations up to the separating slope. -/
structure Fork (P Q H : Plane K) (w v : K) : Prop where
  base : Chart P Q 2 3 26 9 6
  tie : Tie P Q 2 3 6 2 1
  cut : Cut 2 3 26 9 6 2 1 14 7
  split : Split P Q H 2 3 6 2 1
  sep : w ≠ v
  left : (col H).rootMultiplicity w = 3
  right : (col H).rootMultiplicity v = 3

theorem fork (h : Chart P Q 2 3 26 9 6) :
    ∃ U V H w v, Shifts 2 3 9 6 P Q U V ∧ Fork U V H w v := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 26) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  have eq : live 2 3 26 9 26 0 1 6 =
      [⟨2,1,14,7,3,[3]⟩,⟨2,1,14,7,0,[3,3]⟩] := by decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  have hn := s.col_ne t.bp
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩
  · obtain ⟨z,hz,hz'⟩ := Cluster.realize hn ho (show 3 ∈ Opposite.masses L by simp [hl])
    exact ⟨U,V,H,z,0,path,g,t,c,s,hz,hz',h₀⟩
  obtain ⟨z,w,hn,hz,hw⟩ := Sixfold.pair hn ho hl
  exact ⟨U,V,H,z,w,path,g,t,c,s,hn,hz,hw⟩

namespace Fork
variable (h : Fork P Q H w v)
include h

omit [CharZero K] in
theorem square : ∃ g : K[X], g.natDegree = 6 ∧ border (focus 2 1 12 P) = g^2 := by
  obtain ⟨_,hd,⟨a,ha,hp⟩,_⟩ := h.split.normalized h.tie
  obtain ⟨p,hp'⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hn : p ≠ 0 := fun he => ha (by rw [← hp',he]; simp)
  exact ⟨C p*GD.unitLeading (col H),by rw [natDegree_C_mul hn,hd],
    by rw [hp,mul_pow,← map_pow C p,hp']⟩

omit [IsAlgClosed K] in
theorem child (hz : (col H).rootMultiplicity z = 3) :
    Chart (center z (focus 2 1 12 P)) (center z (focus 2 1 18 Q)) 2 3 14 7 3 :=
  h.base.child h.tie h.cut h.split z hz (by decide)

theorem order (hr : PowerRow 2 (focus 2 1 12 P) q f)
    (hz : (col H).rootMultiplicity z = 3) :
    3 ≤ f.rootMultiplicity z ∨ 54 ≤ 2*q+9*f.rootMultiplicity z := by
  obtain ⟨A,B,path,g,t⟩ := OneFifty.terminal_chart (h.child hz)
  exact (path.powerContact g.first t.first).order hr (by decide) (by decide) (by decide)

theorem degree (hr : PowerRow 2 (focus 2 1 12 P) q f) (hq : q ≤ 19) :
    4 ≤ f.natDegree ∧ (q < 18 → 6 ≤ f.natDegree) := by
  have := h.order hr h.left
  have := h.order hr h.right
  have := Cover.two_orders hr.nz h.sep
  omega

theorem lift (hd : x K^35 ∣ P-S^2) :
    ∃ W, x K^19 ∣ focus 2 1 12 P-W^2 := by
  obtain ⟨g,hg,hg'⟩ := h.square
  refine Approx.focus_lift (m := 6) (a := 2) (b := 1) (n := 2) (q := 35) (l := 19)
    (S := S) (P := P) (by decide) (by decide) h.base.first h.tie.first h.tie.bp
    (by decide) hg hg' hd ?_
  intro u L hu hL
  by_contra! ht
  have := h.degree hu (by omega)
  omega

end Fork

theorem order (hc : Chart (center z P) (center z Q) 2 3 26 9 6)
    (hr : PowerRow 2 P q f) (hq : q < 34) :
    6 ≤ f.rootMultiplicity z ∨ 32 ≤ q ∧ 5 ≤ f.rootMultiplicity z := by
  obtain ⟨U,V,H,w,v,path,h⟩ := fork hc
  have e := path.powerContact (n := 2) h.base.first h.tie.first
  rcases e.order hr (by decide) (by decide) (by decide) with hh|hh
  · exact .inl hh
  by_cases hz : 6 ≤ f.rootMultiplicity z
  · exact .inl hz
  obtain ⟨g,hg,hg'⟩ := h.square
  obtain ⟨u,L,hu,hl,ht⟩ := e.descend hr (by decide) (by decide) (by decide)
    (by omega) hg hg'
  have := h.degree hu (by omega)
  omega

end J2.FourSix
