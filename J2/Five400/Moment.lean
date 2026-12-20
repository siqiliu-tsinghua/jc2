module

public import J2.Five400.Level
public import J2.Residue.SwitchedDelay
public import J2.MomentOrder.Single
public import J2.Poles.NestedSplit
public import J2.GD.Count

/-! # The first four exact moments for five quartic centres -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


structure Scene (P Q R : Plane K) (f l : K[X]) (J : K) : Prop where
  data : Data 3 4 20 13 20 1 P Q R f J
  common : CommonRow.Index 3 4 20 127 P Q f 125
  gp : Grid P 3 4 60
  gq : Grid Q 3 4 80
  orbits : Orbits f l 4 4
  masses : Opposite.masses l = [4]

theorem input (g : Routed P Q H z 3 4 80 20 12 4 4 1 4 3 3
    ⟨80,20,[(⟨80,20,17,4,20⟩,[4])]⟩) :
    ∃ (U V R : Plane K) (f l : K[X]) (J : K), Scene U V R f l J := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,k,l,s,ho,hl⟩ := legs.head.orbits
  have hr : 20 = 4+4*k := s.rise
  obtain rfl : k = 4 := by omega
  change PositiveSide P Q T 3 4 100 80 20 12 4 17 4 4 20 13 at s
  obtain ⟨u,v,R,J,hu,hv,h⟩ := s.full_coordinates (γ := 21) rfl rfl (by decide)
  obtain ⟨U,V,S,hs,he⟩ := reduce h ⟨crossing g s hu hv h.toFace,
    IntegralAxis.grid_mod s.first.bound (by decide) u,
    IntegralAxis.grid_mod s.second.bound (by decide) v⟩ ho.order_zero
  exact ⟨U,V,S,_,_,_,hs,he.common,he.gp,he.gq,ho,hl⟩

omit [IsAlgClosed K] in
theorem Scene.order (g : Scene P Q R f l J) (hz : z ∈ f.roots.toFinset) :
    f.rootMultiplicity z = 4 := by
  by_cases hn : z = 0
  · subst z; exact g.orbits.order_zero
  have hx := (root_mem g.data.monic.ne_zero).mp hz
  rw [g.orbits.order hn] at hx ⊢
  have := (Opposite.masses_mem l).mpr ⟨_,(root_mem g.orbits.ne).mpr hx,rfl⟩
  simpa only [g.masses,List.mem_singleton] using this

omit [CharZero K] [IsAlgClosed K] in
theorem other (hf : f ≠ 0) (hd : f.natDegree = 4) (hz : f.rootMultiplicity z = 3)
    (ha : z ≠ a) : f.rootMultiplicity a ≤ 1 := by
  obtain ⟨p,hp,_⟩ := order_factor hf z
  have hn : p ≠ 0 := by intro he; simp [he] at hp; contradiction
  rw [hz] at hp
  rw [hp,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hn,natDegree_pow,
    natDegree_X_sub_C] at hd
  rw [hp,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hn),
    order_pow (X_sub_C_ne_zero _),rootMultiplicity_eq_zero (by simp [IsRoot,sub_eq_zero,ha.symm])]
  have := order_le_degree p a
  omega

theorem Scene.delay (g : Scene P Q R f l J) (hz : f.rootMultiplicity z = 4)
    (hi : i ≤ 24) (hv : Value (center z P) (G*center z Q) 12 512 i v) : v = 0 := by
  have hc := g.data.chart hz (by decide)
  obtain ⟨H,t,c,s,w,hw⟩ := quartic g.data.toFace g.common hz
  by_contra hn
  rw [← pow_one (center z Q)] at hv
  obtain ⟨j,W,he,hu⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first
    (l := 0) (by rw [pow_zero]; exact one_dvd _) (M := 256) (by omega)
  rw [pow_one] at hu
  apply hn
  refine hc.after_split t c s hu (by omega) ?_
  intro a m hm ho
  rw [← unit_order (s.col_ne t.bp)] at ho
  by_cases ha : w = a
  · subst a
    rw [← ho,hw]
    exact .inr ⟨by decide,5,1,by decide +kernel,by decide,rfl,by omega,by decide⟩
  have := other (s.normalized t).1.ne_zero (s.normalized t).2.1 hw ha
  obtain rfl : m = 1 := by omega
  exact .inl ⟨by decide,by omega⟩

theorem Scene.early (g : Scene P Q R f l J) (hi : i ≤ 24)
    (hv : AtIndex P (G*Q) 60 512 i v) : v = 0 := by
  have h := g.data
  have hb : border P = C 1*f^3 := by simpa using h.first
  obtain ⟨w,he,hr⟩ := hv.root_sum (r := 3) (m := 20) hb
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun z hz => ?_
  have ht := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp ((root_mem h.monic.ne_zero).mp hz))
  rw [g.order hz,map_mul] at ht
  exact g.delay (g.order hz) hi ht

theorem Scene.moment (g : Scene P Q R f l J) (hj : j ≤ 4) (hi : 21+j < i) :
    AtIndex P (y K^j*Q) 60 512 i 0 := by
  rw [← vertical_X,← map_pow]
  have h := g.data
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 0) rfl (F' := 0) rfl (by decide) (natDegree_X_pow _) (monic_X_pow _)
    (by omega) ?_
  intro p hp n hn
  exact ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ => g.early (by omega)⟩

end J2.Five400
