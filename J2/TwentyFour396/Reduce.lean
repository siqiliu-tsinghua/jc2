module

public import J2.TwentyFour396.Moment
public import J2.CommonRow.Descendants
public import J2.Path.Witness
import J2.Sixfold.Shift

/-! # The only possible split of the twenty-fourfold point above a centre of mass seventy-two -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles PairColumns CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Stage (P Q H : Plane K) (f L : K[X]) (J z : K) : Prop extends
    Face 3 4 9 2 27 P Q f J where
  nonzero : z ≠ 0
  site : f.rootMultiplicity z = 24
  index : Index 3 4 9 61 P Q f 48
  tie : Tie (center z P) (center z Q) 3 4 24 1 3
  cut : Cut 3 4 9 2 24 1 3 3 5
  split : Split (center z P) (center z Q) H 3 4 24 1 3
  orbits : Orbits (GD.unitLeading (col H)) L 3 0
  orders : masses L = [7,1]

theorem reduce_at (h : Branch P Q H z 99 3 4 72 27 3 1 9 2 24)
    (hc₀ : Centered P Q 3 4 72 27 72)
    (g : Face 3 4 9 2 27 U V (GD.unitLeading (col H)) J)
    (ser : Series (Q^1) (P^2) (V^1) (U^2) (1*(4*27)) 3 1 21) :
    ∃ R L w, Stage U V R (GD.unitLeading (col H)) L J w := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hw : 0 < L.rootMultiplicity (z^3) := hz.symm ▸ h.edge.kp
  obtain ⟨w,hw₀,hw'⟩ := Cluster.realize h.col_ne ht
    ((masses_mem L).mpr ⟨_,(GD.root_mem ht.ne).mpr hw,hz⟩)
  obtain ⟨T,hT⟩ := hc₀.toNormal.horizontal_data
  have he : (GD.unitLeading (col H)).rootMultiplicity w = 24 := (GD.unit_order h.col_ne w).trans hw'
  obtain ⟨i,hi⟩ := CommonRow.index g (z := w) (by rw [he]; decide) (by rw [he]; decide)
  have hm := hi.mem g (l := [24]) (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨w,he⟩) 2
  rw [show candidates 2 3 4 9 2 [24] = [48] by decide +kernel,List.mem_singleton] at hm
  subst i
  have hp : Parent (center w U) 3 9 3 :=
    Cluster.index (D := 9) (l := [24]) g.monic.ne_zero (by decide : 0 < 3)
      one_ne_zero w (by rw [border_center,g.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨w,he⟩)
  obtain ⟨A,B,R,p,q,d,e,M,path,hc,t,u,sp,hs,hl⟩ :=
    hi.choices he (g.chart he (by decide)) hp (by decide +kernel)
  rw [show (live 3 4 9 2 3 0 1 24).filter (compatible 3 4 9 48) =
    [⟨1,3,3,5,0,[1,1,1,1,1,1,1,1]⟩,⟨1,3,3,5,0,[7,1]⟩] by decide +kernel,
    List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hL⟩|⟨rfl,rfl,rfl,rfl,h₀,hL⟩
  · rw [h₀] at hs
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    exact (forbid hT hc₀ ser g he
      (fun hv hi => critical hc t u sp hs hL hv hi)).elim
  rw [h₀] at hs
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact ⟨R,M,w,g,hw₀,he,hi,t,u,sp,hs,hL⟩

theorem reduce (h : Routed P Q H z 3 4 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩) :
    ∃ U V R L J w, Stage U V R (GD.unitLeading (col H)) L J w ∧
      ∀ {n p e : ℕ}, 0 < n*(4*27) → p*(3*9)+3 = n*(4*9)+e →
        Series (Q^n) (P^p) (V^n) (U^p) (n*(4*27)) 3 1 e := by
  obtain ⟨T,hT⟩ := h.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,g,ser⟩ := RatioMoment.right_series h.toBranch
    (hT.minimal.horizontal_right hT.right)
  obtain ⟨R,L,w,hw⟩ := reduce_at h.toBranch h.centered g
    (ser (n := 1) (p := 2) (e := 21) (by decide) rfl)
  exact ⟨U,V,R,L,J,w,hw,@ser⟩

end J2.TwentyFour396
