module

public import J2.SixSplit.Four
public import J2.SixSplit.Three
public import J2.TripleTrace.Half
public import J2.Poles.SwapSelect
public import J2.Path.SingleOrbit

/-! # The two shapes of the sixfold point on the degree 12 column -/

@[expose] public section
noncomputable section
namespace J2.SixSplit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}
    {α β δ b₀ t : K} {L : K[X]}

open Opposite

theorem pair (h : Chart P Q 3 4 12 5 6) (t : Tie P Q 3 4 6 1 2)
    (c : Cut 3 4 12 5 6 1 2 18 9) (s : Split P Q H 3 4 6 1 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 0)
    (hl : masses L = [3]) (hv : Value Q (P^3) 24 400 63 0) : False := by
  obtain ⟨z,hz,hw⟩ := Cluster.realize (s.col_ne t.bp) ho (show 3 ∈ masses L by simp [hl])
  obtain ⟨hm,hd,_,β,hβ,hq⟩ := s.normalized t
  have hh := hv.next_power (by decide) t.ap t.bp t.first t.second
    (j := 95) (M := 400) rfl (by decide)
  have hp := mirror_even t.first (by decide) (by decide) (by decide)
  have hq' := mirror_even t.second (by decide) (by decide) (by decide)
  obtain ⟨v,hu,he⟩ := TripleTrace.half (P := focus 1 2 (4*6) Q) (m := 12) hh (by decide)
    (by rw [hq,natDegree_C_mul hβ,natDegree_pow,hd]) hq'
    (by rw [map_pow]; exact congrArg (·^3) hp) hz (by
      rw [hq,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hβ) (pow_ne_zero _ hm.ne_zero)),
        rootMultiplicity_C,zero_add,order_pow hm.ne_zero,GD.unit_order (s.col_ne t.bp),hw])
    (by decide) (by decide) (by decide)
  have he' : v = 0 := (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  rw [he',map_pow] at hu
  exact three (h.child t c s z hw (by decide)) hu

theorem six (h : Chart P Q 3 4 12 5 6) (hn : Parent P 3 12 2)
    (hv : Value Q (P^2) 24 400 26 0) (hw : Value Q (P^3) 24 400 63 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 3 4 12 5 2 0 1 6 = [⟨1,2,18,9,4,[1]⟩,⟨1,2,18,9,0,[3]⟩] by decide +kernel,
    List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩ <;> rw [h₀] at ho
  · exact four g t c s h₀ ho hl (hv.power_path (by decide) path)
  exact pair g t c s ho hl (hw.power_path (by decide) path)

theorem twentyFirst (h : Branch P Q H z 72 3 4 60 12 6 1 12 5 6) : False := by
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 2) (by decide) (by decide +kernel)
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order h.col_ne]
    have := h.col_zero
    omega
  refine six (g.chart hz (by decide))
    (parent_of_order (by decide) g.monic.ne_zero g.first (dvd_of_eq h₀) _) ?_ ?_
  · exact g.swap_select hz hl (G := 216) (H := 288) (j := 149)
      (by decide) (by decide) (by decide) rfl rfl (by decide) rfl
      (by decide) (by decide) (by decide) (by decide)
  exact g.swap_select hz hl (G := 216) (H := 288) (j := 364)
    (by decide) (by decide) (by decide) rfl rfl (by decide) rfl
    (by decide) (by decide) (by decide) (by decide)

end J2.SixSplit
