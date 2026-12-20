module

public import J2.FourHundred.SixAngle
public import J2.TwoHundred.Pairs
public import J2.Residue.Two
import J2.Poles.Angle
import J2.Cluster.Unique
import J2.Cluster.Normalized
import J2.Residue.RootSum

/-! # The first nonzero local residue in the sixfold cluster -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Six
open Polynomial Residue Cluster Opposite GD TwoHundred

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem critical (g : Chart P Q 5 8 10 4 6) (hpar : Parent P 5 10 2)
    (hv : Value P Q 30 512 i v) (hi : i ≤ 32) : v = 0 ↔ i < 32 := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 5 10 2 := Cluster.transfer hpar path.border_eq.1
  obtain ⟨L,ho,hL⟩ := Cluster.split h hn (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 5 8 10 4 2 0 1 6 = [⟨3,2,2,5,0,[1,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  have hv' := hv.shifts (by decide) path
  by_cases hh : i ≤ 28
  · exact iff_of_true (hv'.early (by decide) t.ap t.bp t.first t.second
      (by omega) (by decide)) (by omega)
  have hh' := hv'.next (by decide) t.ap t.bp t.first t.second (j := 2*i-57)
    (M := 160) (by omega) (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := s.normalized t
  let F := unitLeading (col H)
  have hs : Pairs F := ⟨L,ho,hl⟩
  have hc (z : K) (hz : F.rootMultiplicity z = 1) :=
    h.child t u s z ((GD.unit_order (s.col_ne t.bp) z).symm.trans hz) (by decide)
  constructor
  · intro he
    by_contra! hi'
    have : i = 32 := by omega
    subst i
    rw [he] at hh'
    obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
    obtain ⟨S,hS,_⟩ := h.clock t u s
    obtain ⟨d,hd',hf⟩ := hs.normalized hm hd ⟨S,GD.unit_clock hS⟩
    let J' := (27/10:K)*J
    have hJ' : J' ≠ 0 := mul_ne_zero (by norm_num) hJ
    let b := (-(2*J')*β^2)/(24*α^4*16*d^10*202309632)
    refine hs.no_sum_at hm hd ha hp (by decide)
      (mirror_even t.first (by decide) (by decide) (by decide))
      (mirror_even t.second (by decide) (by decide) (by decide)) hh' (by decide)
      (by decide) (by decide) hd' (show b ≠ 0 by unfold b; simp [ha,hb,hJ',hd']) ?_
    intro z w hz hw
    obtain ⟨hx,he⟩ := hf.values hd' hz
    have hh := contribution (hc z hz) hp hq hj hz hw
    rw [he] at hh
    refine ⟨hx,TwoHundred.scaled_cube (J := J') hd' ha hx ?_⟩
    unfold J'
    linear_combination (3/20)*hh
  intro hi'
  obtain ⟨w,hw,hv⟩ := hh'.root_sum (r:=5) (m:=6) hp ha hm hd (by decide) (by decide) (by omega)
  rw [← hw]
  apply Finset.sum_eq_zero
  intro z hz
  have hm' := (GD.root_mem hm.ne_zero).mp hz
  have ho' : F.rootMultiplicity z = 1 := le_antisymm (hs.simple z) hm'
  have hw' := hv z ((rootMultiplicity_pos hm.ne_zero).mp hm')
  rw [ho'] at hw'
  obtain ⟨_,_,path,_,r⟩ := (hc z ho').forced (by decide +kernel) (by decide : Nat.Coprime 7 4) rfl
  exact (hw'.shifts (by decide) path).early (by decide) r.ap r.bp r.first r.second
    (by omega) (by decide)

end J2.FourHundred.Six
