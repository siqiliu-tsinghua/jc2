module

public import J2.Path.Crossing
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.Poles.Three
public import J2.Cluster.Unique
public import J2.IntegralAxis.Lower
public import J2.Local.Diagonal

/-! # The octuple center at slope seven fifths and its five simple satellites -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

structure Input (P Q H : Plane K) (f L : K[X]) (J a b : K) : Prop extends
    Face 3 4 12 5 12 P Q f J where
  left_ne : a ≠ 0
  right_ne : b ≠ 0
  sep : a ≠ b
  root : f.rootMultiplicity 0 = 8
  one : f.rootMultiplicity a = 2
  two : f.rootMultiplicity b = 2
  level : Level (dir 1 1) P 36
  tie : Tie P Q 3 4 8 7 5
  cut : Cut 3 4 12 5 8 7 5 4 18
  split : Split P Q H 3 4 8 7 5
  orbit : Orbits (GD.unitLeading (col H)) L 5 3

theorem lower (h : Face 3 4 12 5 12 P Q f J) (hz : f.rootMultiplicity 0 = 8)
    (hp : Level (dir 1 7) P 36) :
    ∃ U V, Face 3 4 12 5 12 U V f J ∧ Level (dir 1 1) U 36 := by
  have ht := IntegralAxis.upper h (by decide) (by omega) (by omega) (by decide)
  obtain ⟨U,V,_,hu,_,_,hl,_⟩ := ht.lower_preserving (fun _ _ => True)
    (fun _ _ _ => trivial) trivial (by decide) hp
    (w := dir 0 0) (by simp [dir]) (d := 0) (e := 0)
    (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  exact ⟨U,V,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,hu.first,
    hu.second,h.jn,hu.equation⟩,hl⟩

theorem live_eight : live 3 4 12 5 2 0 1 8 = [⟨7,5,4,18,3,[1]⟩] := by decide +kernel

theorem frame (h : Face 3 4 12 5 12 P Q f J) (hz : f.rootMultiplicity 0 = 8)
    (hp : Level (dir 1 7) P 36) (ha : a ≠ 0) (hb : b ≠ 0) (he : a ≠ b)
    (h₁ : f.rootMultiplicity a = 2) (h₂ : f.rootMultiplicity b = 2) :
    ∃ U V H L, Input U V H f L J a b := by
  obtain ⟨A,B,g,hl⟩ := lower h hz hp
  have hn : Parent A 3 12 2 := by
    have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    simpa only [hc,AlgHom.id_apply] using
      (parent_of_order (D := 12) (by decide) g.monic.ne_zero g.first (dvd_of_eq h₁) 0)
  obtain ⟨U,V,i,j,d,e,path,g',t,c,ht|⟨hlt,H,s,hm⟩⟩ := (g.at_zero hz (by decide)).resolve
  · exact absurd (g'.gridEnd t c ht (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g' (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [live_eight,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,_⟩ := hL
  rw [h₀] at ho
  obtain ⟨w,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  refine ⟨_,_,H,L,⟨⟨g.left,g.right,g.coprime,g.dp,g.bound,g.monic,g.degree,g.clock,
    path.border_eq.1.trans g.first,path.border_eq.2.trans g.second,g.jn,?_⟩,
    ha,hb,he,hz,h₁,h₂,hl.tilt (by decide) w,t,c,s,ho⟩⟩
  rw [localJac_subst_y,g.equation]; simp [shiftY,x,y]

theorem input (h : Branch P Q H z 72 3 4 60 12 6 1 12 5 8) :
    ∃ U V R : Plane K, ∃ f L J a b, Input U V R f L J a b := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 60 12 6 1 12 5 8).corners 3 4 = [(0,[8,2])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  obtain ⟨t,_,ht⟩ := (Opposite.masses_mem (a := 2) L).mp (by simp [hc.2])
  have hh := h.column_positions ho
  have tn : t ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero hh.nz] at ht
    omega
  have tn' : t ≠ z^6 := fun he => by rw [he,hz] at ht; omega
  have hn := pow_ne_zero 6 h.root_ne
  have hd : L.natDegree = 10 := by rw [← Opposite.masses_total,hc.2]; rfl
  have ht' := g.translate (z^6)
  suffices ∃ U V H' L', Input U V H' ((GD.unitLeading (col H)).comp (X+C (z^6))) L' j
      (-(z^6)) (t-z^6) by
    obtain ⟨U',V',H',L',h'⟩ := this
    exact ⟨U',V',H',_,L',_,_,_,h'⟩
  apply frame ht'.toFace _ ht'.table.first (neg_ne_zero.mpr hn) (sub_ne_zero.mpr tn')
    (fun he => tn (by linear_combination -he))
  all_goals rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  · rw [neg_add_cancel,hh.order_zero,hd]
  · rw [sub_add_cancel,hh.order tn,pow_one,ht]
  rw [zero_add,hh.order hn,pow_one,hz]

end J2.FiveOrbit
