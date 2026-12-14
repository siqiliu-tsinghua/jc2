module

public import J2.TwoFifty.Pairs
public import J2.TwoFifty.Profile

/-! # The fourth trace excludes the sextuple corner of type 2 to 5 -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
    {f : Polynomial K} {z J w t : K}

theorem sextuple (h : Data 2 5 10 4 10 6 P Q R f J) (p : TwoHundred.Positions f w t) :
    Value (center w Q) ((center w P)^3) 30 200 12 0 := by
  obtain ⟨S,hs⟩ := exchange h
  obtain ⟨B,T,hT,he⟩ := hs.power_vanish (p := 3) (i := 12) (j := 54)
    (G := 250) (H := 100) (c := 4) (by decide) (by decide) h.source.swap
    (by decide) rfl rfl (by decide) rfl (by decide) 200
  have hb := hT.border_of_degree (by decide) (h.monic.pow 5)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.second])
  have hv := hT.isolate_power (i := 12) hb h.monic h.degree
    (by decide) (by decide) (by decide) p.nd p.pos p.total (h.source.swap.power 3)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl
        · rw [p.origin]; decide
        · rw [p.light]; decide)
  rw [p.heavy,map_pow] at hv
  exact he ▸ hv

theorem third (h : Branch P Q H z 50 2 5 40 10 5 1 10 4 6) : False := by
  obtain ⟨P,Q,R,f,J,w,t,h,p⟩ := profile (Or.inl rfl) h
  have hv := sextuple h p
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := (h.chart p.heavy (by decide)).resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 10) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 2 5 10 4 10 0 1 6 = [⟨3,2,2,5,0,[1,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact exclude_split g t u s ⟨L,ho,hl⟩ (hv.power_path (by decide) path)

end J2.TwoFifty
