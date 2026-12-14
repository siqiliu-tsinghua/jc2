module

public import J2.TwoFifty.Early
public import J2.TwoFifty.TripleResidue
public import J2.TwoFifty.TripleRoot
public import J2.GD.Approximate

/-! # Two terminal triple roots after the late 3/2 split -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H S R : Plane K} {f : Polynomial K} {J z w t : K}

structure Late (U V H : Plane K) (z : K) : Prop where
  chart : Chart U V 4 5 10 4 6
  tie : Tie U V 4 5 6 3 2
  cut : Cut 4 5 10 4 6 3 2 2 5
  split : Split U V H 4 5 6 3 2
  nz : z ≠ 0
  pos : (col H).rootMultiplicity z = 3
  neg : (col H).rootMultiplicity (-z) = 3

theorem late (h : Data 4 5 10 4 10 6 P Q R f J) (p : TwoHundred.Positions f w t) :
    ∃ U V H z, Shifts 4 5 4 6 (center w P) (center w Q) U V ∧ Late U V H z := by
  have hv := first_order h p
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := (h.chart p.heavy (by decide)).resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 10) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 4 5 10 4 10 0 1 6 = [⟨1,2,14,7,4,[1]⟩,⟨3,2,2,5,0,[3]⟩]
    by decide +kernel,List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩ <;> rw [h₀] at ho
  · exact False.elim (no_early g t u s ho hl (hv.shifts (by decide) path))
  obtain ⟨z,hz,hz'⟩ := Cluster.realize (s.col_ne t.bp) ho (show 3 ∈ Opposite.masses L by simp [hl])
  refine ⟨_,_,_,_,path,g,t,u,s,hz,hz',?_⟩
  rw [← GD.unit_order (s.col_ne t.bp),ho.order (neg_ne_zero.mpr hz),neg_sq,
    ← ho.order hz,GD.unit_order (s.col_ne t.bp),hz']

theorem late_tie (h : Chart P Q 4 5 2 5 3) : Tie P Q 4 5 3 1 2 := by
  obtain ⟨_,_,path,_,ht⟩ := h.forced (a := 1) (b := 2)
    (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ht

theorem late_residue (h : Face 4 5 2 5 6 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hv : Value (center z Q) (center z (P^2)) 15 160 5 0) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have g := h.chart hz (by decide)
  have t := late_tie g
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  rw [map_pow] at hv
  obtain ⟨T,hT,hr,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.second
    (t.first.inward_power 2) rfl (by decide) ht.db
  rw [t.first.initial_power] at hdiv
  obtain ⟨f,g,hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 13) rfl
  exact hh.swapped_nonzero (j := 1) (i := 2) TripleResidue.test
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hT (by simpa using hdiv) (hr.trans (zero_mul _))

theorem late_root (h : Face 4 5 2 5 6 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hs : x K^3 ∣ P-S^4) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have g := h.chart hz (by decide)
  have t := late_tie g
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨f,g',hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 13) rfl
  have hd : x K^3 ∣ center z P-(center z S)^4 := by
    simpa only [center,map_pow,map_sub,subst_x] using map_dvd (center z) hs
  obtain ⟨l,hl,hl'⟩ := GD.root_approximation hh.small g.first t.first t.coprime t.ap t.bp
    (by decide) (by decide) hh.unit (d := 2) (by decide) (by decide) (by decide) hd
  have hv := hh.jet_nonzero (m := 6) (n := 7) (p := 31) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl (by omega) TripleRoot.test
  exact hv (coeff_eq_zero_of_natDegree_lt (by omega))

theorem Late.nonzero (l : Late U V H z) (hv : Value V (U^2) 30 250 31 0) : False := by
  obtain ⟨a,b,J,_,hb,hf⟩ := normalized_child l.chart l.tie l.cut l.split
  have he := hv.next_power (j := 5) (M := 160) (by decide) l.tie.ap l.tie.bp
    l.tie.first l.tie.second (by decide) (by decide)
  let P := MvPolynomial.C a*focus 3 2 (4*6) U
  let Q := MvPolynomial.C b*focus 3 2 (5*6) V
  have ht : AtIndex Q (P^2) 30 160 5 0 := by
    unfold P
    rw [mul_pow,← map_pow]
    exact he.scale_zero hb (a^2)
  have hn := l.split.col_ne l.tie.bp
  have h₁ := (GD.unit_order hn z).trans l.pos
  have h₂ := (GD.unit_order hn (-z)).trans l.neg
  have h₀ := (neg_ne_self.mpr l.nz).symm
  obtain ⟨v,hs,hw⟩ := ht.all_roots (c := 1) (r := 5)
    (by rw [map_one,one_mul]; exact hf.second) one_ne_zero hf.monic hf.degree
    (by decide) (by decide) (by decide) (show [z,-z].Nodup by simp [h₀])
    (by intro y hy; simp at hy; rcases hy with rfl|rfl <;> omega) (by simp [h₁,h₂])
  have h₃ := hw z (by simp)
  have h₄ := hw (-z) (by simp)
  rw [h₁] at h₃
  rw [h₂] at h₄
  have hp : mirror P = P := by
    have hm : mirror (focus 3 2 (4*6) U) = focus 3 2 (4*6) U :=
      mirror_even l.tie.first (by decide) (by decide) (by decide)
    unfold P
    rw [map_mul,hm,mirror,subst_C]
  have hq : mirror Q = Q := by
    have hm : mirror (focus 3 2 (5*6) V) = focus 3 2 (5*6) V :=
      mirror_even l.tie.second (by decide) (by decide) (by decide)
    unfold Q
    rw [map_mul,hm,mirror,subst_C]
  have hq' := h₃.paired h₄ hq (by rw [map_pow,hp]) (by decide) (by decide)
    (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← hq'] at hs
  rw [show v z = 0 by linear_combination hs/2] at h₃
  exact late_residue hf h₁ h₃

end J2.TwoFifty
