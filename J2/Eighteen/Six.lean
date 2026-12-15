module

public import J2.Eighteen.Three
public import J2.Residue.CarryPowers

/-! # Two triples of simple roots over zero in the quartic cover -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}

theorem simple (h : Chart P Q 2 3 12 20 1) (hv : Value Q (P^3) 3 120 32 v) :
    v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 10 1)
    (by decide)
  obtain ⟨B,R,hw,hb,he⟩ := hv.power_path (by decide) path
  have hh := hw.zoom (by decide) hb t.ap t.bp t.second (by decide : 10*3+60 ≤ 1*120)
  have hp := t.first.inward_power 3
  rw [← Nat.cast_mul] at hp
  rw [zoom_eq hp] at hh
  have ht := hh.cancel (by decide : 1*32+10*(3-1) < 60)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
  rw [entry_zoom 10 (by decide : 0 < 1),he] at ht
  exact ht

open Opposite

theorem six_split {τ σ : ℤ} (h : Chart P Q 2 3 6 7 6)
    (hp : Grid P 5 4 τ) (hq : Grid Q 5 4 σ) :
    ∃ (H : Plane K) (L : K[X]), Tie P Q 2 3 6 1 3 ∧ Cut 2 3 6 7 6 1 3 12 20 ∧
      Split P Q H 2 3 6 1 3 ∧ (col H).rootMultiplicity 0 = 0 ∧
      Orbits (GD.unitLeading (col H)) L 3 0 ∧ masses L = [1,1] := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,ht⟩ := h.resolve
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  rcases ht with he|⟨hlt,H,s,hm⟩
  · exact absurd (g.gridEnd t u he hp hq) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index hp hq t u hlt s hm
  have hlist : live 2 3 6 7 6 5 4 6 = [⟨1,3,12,20,0,[1,1]⟩] := by decide +kernel
  simp only [hlist,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact ⟨H,L,t,u,s,h₀,ho,hl⟩

theorem six {τ σ : ℤ} (h : Chart P Q 2 3 6 7 6)
    (hp : Grid P 5 4 τ) (hq : Grid Q 5 4 σ) (hv : Value Q (P^3) 18 300 17 v) :
    v = 0 := by
  obtain ⟨H,L,t,u,s,h₀,ho,hl⟩ := six_split h hp hq
  obtain ⟨B,R,hr,he⟩ := hv.next_power (by decide) t.ap t.bp t.first t.second
    (j := 32) (M := 120) (by decide) (by decide)
  by_contra hn
  obtain ⟨z,k,A,D,hk,_,_,hw,hv',ha,hv''⟩ := hr.local_pole
    (by decide) (by decide : 32 < 120) (he.trans_ne hn)
  obtain ⟨hm,hd,_,⟨β,hβ,hb⟩⟩ := s.normalized t
  have hc := s.col_ne t.bp
  change (border (focus 1 3 (3*6) Q)).rootMultiplicity z = k at hw
  rw [hb,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hβ) (pow_ne_zero _ hm.ne_zero)),
    rootMultiplicity_C,order_pow hm.ne_zero,GD.unit_order hc] at hw
  have hz : z ≠ 0 := by intro he; rw [he,h₀] at hw; omega
  have ho' := ho.order hz
  rw [GD.unit_order hc] at ho'
  have hz' : (col H).rootMultiplicity z ∈ masses L :=
    (masses_mem _).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega),ho'.symm⟩
  simp [hl] at hz'
  have h' := h.child t u s z hz' (by decide)
  rw [show k = 3 by omega] at hv' ha hv''
  rw [map_pow] at hv'
  exact hv'' (simple h' ⟨A,D,hv',ha,rfl⟩)

end J2.Eighteen
