module

public import J2.FourHundred.QuarticOrbitHalves
import J2.Cover.Orbit

/-! # The two splittings of a fourth-order center and the isolated triple contribution -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

abbrev left (U : Plane K) := focus 3 1 (2*4) U
abbrev right (V : Plane K) := focus 3 1 (5*4) V

structure Fork (P Q U V : Plane K) (f : K[X]) (z : K) : Prop where
  path : Shifts 2 5 7 4 P Q U V
  tie : Tie U V 2 5 4 3 1
  sheet : Layer (left U) (right V) f 4 8 4
  heavy : f.rootMultiplicity z = 3

theorem fork_or_half (h : Chart P Q 2 5 20 7 4) :
    (∃ U V f z, Fork P Q U V f z) ∨ (∃ U V f, Half P Q U V f 7 2 9 4 5) := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t c hlt s hm
  have hcases : (live 2 5 20 7 4 0 1 4).all (fun w =>
      decide (w.a = 3 ∧ w.b = 1 ∧ w.d = 8 ∧ w.e = 4 ∧
        (w.zero = 3 ∨ 3 ∈ w.orders) ∨ w.a = 9 ∧ w.b = 2 ∧ w.d = 4 ∧ w.e = 5 ∧
        w.zero = 0 ∧ w.orders = [2])) = true := by decide +kernel
  have hn := s.col_ne t.bp
  rcases of_decide_eq_true (List.all_eq_true.mp hcases _ hL) with
    ⟨rfl,rfl,rfl,rfl,h₀⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨z,hz⟩ : ∃ z : K, (col H).rootMultiplicity z = 3 := by
      rcases h₀ with h₀|h₀
      · exact ⟨0,h₀⟩
      obtain ⟨z,_,hz⟩ := Cluster.realize hn ho h₀
      exact ⟨z,hz⟩
    exact .inl ⟨_,_,_,_,path,t,layer g t c s,(GD.unit_order hn _).trans hz⟩
  · exact .inr ⟨_,_,_,half path (k:=2) (by decide) (by decide) g t c s ho h₀ hl⟩

namespace Fork

theorem select (h : Fork P Q U V f z) (hj : j < 16)
    (hv : AtIndex ((left U)^2) (G*right V) 16 128 j v) :
    Value ((center z (left U))^2) (center z (G*right V)) 12 128 j v := by
  obtain ⟨a,ha,hw⟩ := h.sheet.sum (by omega) hv
  have hf := h.sheet.monic.ne_zero
  have hz := (rootMultiplicity_pos hf).mp (by rw [h.heavy]; decide)
  have hu := hw z hz
  rw [h.heavy] at hu
  rw [← ha,Finset.sum_eq_single_of_mem z ((GD.root_mem hf).mpr
      (by rw [h.heavy]; decide))]
  · exact hu
  intro t ht hn
  have ht' := (GD.root_mem hf).mp ht
  have hs := Cover.two_orders hf hn
  rw [h.heavy,h.sheet.degree] at hs
  have hr : f.rootMultiplicity t = 1 := by omega
  have ht₁ := hw t ((rootMultiplicity_pos hf).mp ht')
  rw [hr,map_mul] at ht₁
  exact weight (squared (h.sheet.source.centered t)) ht₁ (by decide) (by omega)
    (by decide) (by omega)

theorem before (h : Fork P Q U V f z) (hi : i < 26)
    (hv : Value (P^2) (G*Q) 16 512 i v) : v = 0 := by
  obtain ⟨G',hv'⟩ := shift_weight h.path (by decide) hv
  by_contra hn
  obtain ⟨j,W,hj,hw⟩ := through h.tie (by decide) hv' hn (m:=128) (by decide)
  have hh := h.select (by omega) hw
  rw [map_mul] at hh
  exact hn (low (h.sheet.chart z h.heavy (by decide)) (by omega) hh)

omit [CharZero K] [IsAlgClosed K] in
theorem read (h : Fork P Q U V f z) (hv : Value (U^2) (y K^p*V) 16 512 i v)
    (hp : p ≤ 10) (hj : j+15+3*p = i) :
    AtIndex ((left U)^2) (y K^p*right V) 16 128 j v := by
  have u : Value (U^2) (y K^p*V^1) (2*(2*4)) 512 i v := by rwa [pow_one V]
  have t := h.tie
  have g := u.weighted_child (j:=j) (M:=128) (by decide) t.ap t.bp
    (t.first.inward_power 2) t.second (by omega) (by omega)
  rw [t.first.focus_power,pow_one] at g
  exact g

end Fork

namespace Fork

theorem linear (h : Fork P Q U V f z)
    (h₀ : Before (U^2) V 16 512 i 10) (hi : i ≤ 31)
    (hj : j+18 = i) (hv : Value (U^2) (y K^1*V) 16 512 i v) :
    Value ((center z (left U))^2) (y K^1*center z (right V)) 12 128 j v := by
  have hw := h.select (j:=j) (by omega) (h.read hv (by decide) (by omega))
  have ht := h.select (j:=j) (by omega) (h.read (h₀ (j+15) (by omega) 0 (by decide))
    (by decide) (by omega))
  rw [pow_zero,one_mul] at ht
  have u := hw.add (ht.pad (-z) 0)
  rw [mul_zero,add_zero] at u
  convert u using 1
  simp only [map_mul,pow_one,pow_zero,one_mul,center,subst_y,map_neg]
  ring

theorem first (h : Fork P Q U V f z)
    (h₀ : Before (P^2) Q 16 512 i 10) (hi : 26 ≤ i) (hn : i ≤ 31)
    (hv : Value (P^2) (y K^1*Q) 16 512 i v) : v = 0 ↔ i < 31 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 18 ≤ i by omega)
  have u := h₀.along (by omega) (by omega) (by decide) h.path (by decide) le_rfl hv
  have hp : Before (U^2) V 16 512 (j+18) 10 :=
    fun l hl p hq => h₀.along (by omega) (by omega) (by decide) h.path hq hl.le
      (h₀ l hl p hq)
  have hw := h.linear hp hn rfl u
  rw [triple_linear (h.sheet.chart z h.heavy (by decide)) (by omega)
    (by omega) (i:=j) (hp:=?_) hw]
  · omega
  intro l hl p hq
  rcases Nat.eq_zero_or_pos p with rfl|hpos
  · have ht := h.select (j:=l) (by omega)
      (h.read (hp (l+15) (by omega) 0 (by decide)) (by decide) (by omega))
    simpa only [pow_zero,one_mul] using ht
  · obtain rfl : p = 1 := by omega
    exact h.linear (i:=l+18) (fun i hi => hp i (by omega)) (by omega)
      rfl (hp (l+18) (by omega) 1 (by decide))

theorem high (h : Fork P Q U V f z)
    (h₀ : Before (P^2) Q 16 512 i 10) (hi : 26 ≤ i) (hn : i ≤ 31)
    (hp : 2 ≤ p) (hp' : p ≤ 10)
    (hv : Value (P^2) (y K^p*Q) 16 512 i v) : v = 0 := by
  have u := h₀.along (by omega) (by omega) (by decide) h.path hp' le_rfl hv
  by_cases he : i < 15+3*p
  · exact lower (by decide) h.tie.ap h.tie.bp (h.tie.first.inward_power 2) h.tie.second
      (p:=p) (G:=1) (by rwa [mul_one]) (by omega) (by omega)
  have hw := h.select (j:=i-(15+3*p)) (by omega) (h.read u hp' (by omega))
  rw [map_mul] at hw
  exact low (h.sheet.chart z h.heavy (by decide)) (by omega) hw

end Fork

end J2.FourHundred.QuarticOrbit
