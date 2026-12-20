module

public import J2.Twelve400.Split
public import J2.TwoHundred.Pairs
public import J2.Residue.SwitchedDelay
public import J2.MomentOrder.Single

/-! # The sixfold child of the half-slope split -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open TwoHundred

structure Fork (P Q H : Plane K) : Prop where
  chart : Chart P Q 3 4 28 7 6
  tie : Tie P Q 3 4 6 9 2
  cut : Cut 3 4 28 7 6 9 2 2 5
  split : Split P Q H 3 4 6 9 2
  sites : Central (unitLeading (col H)) ∨ Pairs (unitLeading (col H))

theorem fork (h : Chart P Q 3 4 28 7 6) :
    ∃ U V H, Shifts 3 4 7 6 P Q U V ∧ Fork U V H := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  have eq : live 3 4 28 7 6 0 1 6 =
      [⟨9,2,2,5,4,[1]⟩,⟨9,2,2,5,0,[1,1,1]⟩] := by decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩ <;>
    refine ⟨U,V,_,path,g,t,u,s,?_⟩
  · have hu := s.col_ne t.bp
    obtain ⟨x,hx,hx'⟩ := Cluster.realize hu ho (show 1 ∈ Opposite.masses L by simp [hl])
    have hy : -x ≠ 0 := neg_ne_zero.mpr hx
    refine .inl ⟨(unit_order hu 0).trans h₀,x,-x,hx,hy,
      fun he => hx (by linear_combination he/2),(unit_order hu x).trans hx',?_⟩
    rw [ho.order hy,neg_sq,← ho.order hx,unit_order hu,hx']
  · rw [h₀] at ho
    exact .inr ⟨L,ho,hl⟩

theorem Fork.pairs (h : Fork P Q H) (hp : Pairs (unitLeading (col H)))
    (hv : Value P Q 18 512 33 0) : False := by
  have t := h.tie
  have s := h.split
  obtain ⟨hm,hd,⟨α,hα,h₁⟩,β,hβ,h₂⟩ := s.normalized t
  obtain ⟨S,hs,_⟩ := h.chart.clock t h.cut s
  obtain ⟨d,hd',hf⟩ := hp.normalized hm hd ⟨S,unit_clock hs⟩
  obtain ⟨J,hJ,h₃⟩ := Cluster.source h.chart t h.cut
  have hu := hv.next (j := 3) (M := 160) (by decide) t.ap t.bp t.first t.second rfl (by decide)
  refine hp.no_sum hm hd hα h₁ (by decide)
    (mirror_even t.first (by decide) (by decide) (by decide))
    (mirror_even t.second (by decide) (by decide) (by decide)) hu hd'
    (t := (-(2*J)*β^2)/(24*α^4*16*d^10*202309632)) (by simp [hα,hβ,hJ,hd']) ?_
  intro z v hz hw
  obtain ⟨hx,he⟩ := hf.values hd' hz
  rw [unit_order (s.col_ne t.bp)] at hz
  have hz' := (unit_order (s.col_ne t.bp) z).trans hz
  have hh := TwoHundred.contribution (h.chart.child t h.cut s z hz (by decide))
    h₁ h₂ h₃ hz' hw
  rw [he] at hh
  exact ⟨hx,scaled_cube hd' hα hx hh⟩

theorem switched_delay (h : Chart P Q 3 4 28 7 6)
    (hi : i ≤ 58) (hv : Value Q (G*P^2) 24 512 i v) : v = 0 := by
  obtain ⟨_,_,_,path,g⟩ := fork h
  obtain ⟨W,_,hw⟩ := path.switched_weight hv (by decide)
  have t := g.tie
  exact hw.early (by decide) t.ap t.bp t.second (n := 36)
    (by simpa using (nonpos W 9 2).mul (t.first.inward_power 2)) (by omega) (by decide)

end J2.Twelve400
