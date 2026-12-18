module

public import J2.Nine375.Central
public import J2.Nine375.HalfJet
public import J2.FiveOrbit.Weight
public import J2.Approx.Window

/-! # The weighted square at a quintuple center and the third coefficient of a half power -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

theorem half_jet {A B T : K[X]} (h : EndForm 4 5 5 4 A B z J) (hn : J ≠ 0)
    (hd : T.degree < 40) (hr : T.coeff 39 = 0) (ht : A^2 ∣ X^1*B^2-T) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 2 t.rp (by decide : 0 < 3+1) t.jet.base
  have hv := t.jet_nonzero (m := 5) (n := 6) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 31) (by decide) (by decide) (by decide) hl hl' HalfJet.test
  exact hv (t.missing (p := 2) (j := 2) (d := 3) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr ht hl)

theorem central_five (h : Face 4 5 3 5 9 P Q f J)
    (ho : Orbits f L 2 5) (hl : Opposite.masses L = [1,1])
    (hp : Grid (center 0 P) 3 2 (-108)) (hq : Grid (center 0 Q) 3 2 (-135))
    (hv : AtIndex (P^2) (y K*Q^2) 72 320 6 0) : False := by
  have hz := ho.order_zero
  have hb : border (P^2) = C 1*f^8 := by
    rw [map_one,one_mul,map_pow,h.first,← pow_mul]
  obtain ⟨w,he,hw⟩ := hv.root_sum (r := 8) (m := 9) hb one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have h₀ : (0:K) ∈ f.roots.toFinset := (GD.root_mem h.monic.ne_zero).mpr (by omega)
  have he' : w 0 = 0 := by
    rw [Finset.sum_eq_single_of_mem 0 h₀] at he
    · exact he
    intro z hz' hn
    have hr := (GD.root_mem h.monic.ne_zero).mp hz'
    have hk : f.rootMultiplicity z = 1 := by
      rw [ho.order hn] at hr ⊢
      have ht := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hr,rfl⟩
      simpa [hl] using ht
    have hh := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp hr)
    rw [hk] at hh
    obtain ⟨U,V,path,_,t⟩ := (h.chart hk (by decide)).forced (a := 11) (b := 4)
      (by decide +kernel) (by decide) rfl
    obtain ⟨a,T,ht⟩ := path.carry_powers
    have hc : Carry (center z (P^2)) (center z (Q^2)) (U^2) (V^2) a T := by
      rw [map_pow,map_pow]
      exact ht 2 2
    exact hc.early hh (by decide) t.ap t.bp (t.first.inward_power 2) (t.second.inward_power 2)
      (d := 0) (by simp) (by decide) (by decide)
  have hv' := hw 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hz,he'] at hv'
  have hs : center (0:K) (y K) = y K := by simp [center]
  rw [map_pow,map_mul,hs,map_pow] at hv'
  have g := h.chart hz (by decide)
  obtain ⟨U,V,path,g',t⟩ := g.forced_grid g.parent_index hp hq
    (by decide +kernel) (by decide : Nat.Coprime 1 2) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at hG
  have h' := t.endForm g' path h.first h.second (h.centered 0) hG (d := 1) rfl (by decide) rfl
  have hf := sharpen (d := 4) t hp hq (by decide) (by intro q hq; omega) h'
  obtain ⟨M,hd,hr,hdiv⟩ := hv'.weighted_power_leading (by decide) t.ap t.bp
    t.first (t.second.inward_power 2) (MomentLead.y _ _ _) rfl (by decide) hf.da
  rw [t.second.initial_power] at hdiv
  exact half_jet hf (by norm_num [h.jn]) hd (hr.trans (zero_mul _)) hdiv

theorem three_halves (h : Chart P Q 4 5 15 4 9) (t : Tie P Q 4 5 9 3 2)
    (c : Cut 4 5 15 4 9 3 2 3 5) (s : Split P Q H 4 5 9 3 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 5) (hl : Opposite.masses L = [1,1])
    (hv : Tests P Q) : False := by
  obtain ⟨a,b,J,ha,_,g⟩ := normalized_child h t c s
  refine central_five g ho hl (focus_grid t.first a) (focus_grid t.second b) ?_
  have hv' : Value (P^2) (y K^1*Q^2) 72 800 33 0 := by simpa using hv.pair
  have ht : AtIndex (focus 3 2 (2*(4*9)) (P^2))
      (focus 3 2 (1+2*(5*9)) (y K^1*Q^2)) 72 320 6 0 :=
    hv'.next (by decide) t.ap t.bp (t.first.inward_power 2)
      (t.second.ypow_mul 1 2) rfl (by decide)
  rw [t.first.focus_power,t.second.focus_ypow_mul,pow_one] at ht
  rw [mul_pow,mul_pow,← map_pow,← map_pow,mul_left_comm (y K)]
  exact ht.scale_zero (pow_ne_zero _ ha) _

end J2.Nine375
