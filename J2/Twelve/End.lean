module

public import J2.Twelve.Double
public import J2.MomentOrder.Single

/-! # Both surviving slopes of the twelvefold column contradict the moment ceiling -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

open MomentOrder

theorem tests (t : FullClass 2 3 20 4 20 6 12 4 P Q R f J) :
    Value P Q 24 512 22 0 ∧ Value Q (P^7) 36 512 222 0 := by
  have hl := fun z => t.others (by decide) (by decide) (z := z)
  constructor
  · rw [← pow_one Q]
    exact single_test t.source (by decide) t.table.first t.table.second t.first t.monic
      t.degree (by decide) (by decide) (by decide) (E' := 200) rfl (F' := 300) rfl
      (by decide) t.root (by decide) hl (by decide) (by decide) (by decide) (by decide)
  exact single_test t.source.swap (by decide) t.table.second t.table.first t.second t.monic
    t.degree (by decide) (by decide) (by decide) (E' := 300) rfl (F' := 200) rfl
    (by decide) t.root (by decide) hl (by decide) (by decide) (by decide) (by decide)

theorem column (h : Chart P Q 2 3 20 4 12) (hv : Value P Q 24 512 22 0)
    (hw : Value Q (P^7) 36 512 222 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 20) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 3 20 4 20 0 1 12 = [⟨1,2,28,7,0,[6]⟩,⟨3,2,4,5,0,[2,2,2]⟩]
    by decide +kernel,List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · rw [h₀] at ho
    obtain ⟨A,B,hc,hv'⟩ := descend g t c s ho hl (by decide) (by decide)
      (by decide) (j := 311) rfl (M := 512) (by decide) (by decide) (by decide)
      (swap_path path (by decide) hw)
    exact six hc hv'
  rw [h₀] at ho
  exact high g t c s ho hl (hv.shifts (by decide) path)

theorem impossible (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 12) : False := by
  obtain ⟨U,V,R,f,J,t⟩ := full_class h (γ := 6) rfl rfl (l := 4)
    (by decide) (by decide) (by decide +kernel)
  exact (tests t).elim (column (t.at_zero t.root (by decide)))

end J2.Twelve
