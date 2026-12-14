module

public import J2.TwoTen.Ten.Split
public import J2.HundredEight.Slopes

/-! # The slope one half and its conjugate sevenfold roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] {P Q R H : Plane K} {z b J : K}
  {f L : Polynomial K}

abbrev Input (P Q R : Plane K) (z J : K) :=
  Data 2 3 12 2 24 4 P Q R (X^20*(X+C z)^4) J

theorem options : live 2 3 12 2 12 0 1 20 = [⟨1,2,4,3,0,[7,1,1,1]⟩] := by
  decide +kernel

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem input (h : Branch P Q H z 84 2 3 60 24 3 1 12 2 20) :
    ∃ (U V W : Plane K) (a J : K), a ≠ 0 ∧ Input U V W a J := by
  obtain ⟨U,V,W,F,J,g,hw,h₀,_⟩ := input_column h (γ := 4) rfl rfl
  have hn := pow_ne_zero 3 h.root_ne
  have hh := Cover.two_orders g.monic.ne_zero hn
  rw [hw,g.degree] at hh
  have := h.col_zero
  have he := two_roots (a := 4) (b := 20) g.monic hn g.degree (by omega) hw
  have ht := g.translate (z^3)
  rw [he,mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at ht
  exact ⟨_,_,_,_,_,hn,ht⟩

theorem resolve (g : Chart P Q 2 3 12 2 20) :
    ∃ H L, Tie P Q 2 3 20 1 2 ∧ Cut 2 3 12 2 20 1 2 4 3 ∧
      Split P Q H 2 3 20 1 2 ∧ Orbits (unitLeading (col H)) L 2 0 ∧ masses L = [7,1,1,1] := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 2 12 12 := fun _ _ h _ => h
  obtain ⟨L,ho,hL⟩ := Cluster.split h hn (grid_one _) (grid_one _) t u hlt s hm
  rw [options,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  rw [h₀] at ho
  exact ⟨H,L,t,u,s,ho,hl⟩

end J2.TwoFiftyTwo.Twenty
