module

public import J2.ThreeNinetyEight.Table
public import J2.TwoFiftyTwo.Links
public import J2.CommonRow.Compatible

/-! # A triple and a marked eightfold crossing on the 33-row -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

namespace Eight

theorem split_five {i N : ℕ}
    (h : Chart P Q 2 3 33 17 3) (t : Tie P Q 2 3 3 5 1)
    (u : Cut 2 3 33 17 3 5 1 18 12) (g : Split P Q H 2 3 3 5 1)
    (hz : (col H).rootMultiplicity z = 2)
    (hi : 20 ≤ i) (hj : i ≤ 34) (hN : 166 < N)
    (hv : Value P Q 6 N i a) : a = 0 := by
  have hc := h.child t u g z hz (by decide)
  obtain ⟨B,W,hw,he⟩ := hv.next (by decide) t.ap t.bp t.first t.second
    (j := i-20) (M := 90) (by omega) (by omega)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hx (w : K) : (border B).rootMultiplicity w =
      2*(GD.unitLeading (col H)).rootMultiplicity w := by
    rw [hb,order_pow hm.ne_zero]
  have hz' : (GD.unitLeading (col H)).rootMultiplicity z = 2 :=
    (GD.unit_order (g.col_ne t.bp) z).trans hz
  have hz'' : (border B).rootMultiplicity z = 4 := by rw [hx,hz']
  have hv' := hw.select hz'' (by decide) (by decide) (by omega : i-20+2*(2*18) < 90)
    (h.focus_source t u) (by
      intro w hw _
      rw [hx]
      have ht := Cover.two_orders hm.ne_zero hw
      rw [hz',hd] at ht
      constructor
      · omega
      have := mul_nonpos_of_nonpos_of_nonneg (show (↑(2*18:ℕ):ℤ)+↑(i-20:ℕ)-↑(3*18:ℕ) ≤ 0 by omega)
        (Int.natCast_nonneg (2*(GD.unitLeading (col H)).rootMultiplicity w))
      omega)
  rw [he] at hv'
  obtain ⟨U,V,path,_,s⟩ := hc.forced (by decide +kernel)
    (by decide : Nat.Coprime 26 3) (by decide)
  exact (hv'.shifts (by decide) path).early (by decide) s.ap s.bp s.first s.second
    (by omega) (by decide)

theorem side_triple : SideVanish K 2 3 33 17 3 34 := by
  intro P Q k i N w hl hi ht h hv
  have hk := h.heavy
  rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
  · obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel)
      (by decide : Nat.Coprime 148 9) (by decide)
    exact (hv.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
      (by omega) (by omega)
  obtain ⟨U,V,a,b,d,e,path,g,t,u,hs⟩ := h.resolve
  have hv' := hv.shifts (by decide) path
  by_cases hlt : b*i < 4*a
  · apply hv'.early (by decide) t.ap t.bp t.first t.second
    · omega
    have := Nat.mul_le_mul_left b (show 167 ≤ N by omega)
    have := u.weight
    omega
  have hle := Nat.mul_le_mul_left b hi
  have hb := t.bp
  rcases hs with h₁|⟨h₁,L,h₂,h₃⟩
  · have := u.critical_eq h₁ g.bound (by decide)
    omega
  obtain ⟨F,ho,hm⟩ := Cluster.split g (show Parent U 2 33 33 from fun _ _ ht _ => ht)
    (grid_one _) (grid_one _) t u h₁ h₂ h₃
  have hall : (live 2 3 33 17 33 0 1 3).all (fun y => decide (34*y.b < 4*y.a ∨
      y.a = 5 ∧ y.b = 1 ∧ y.d = 18 ∧ y.e = 12 ∧ (y.zero = 2 ∨ 2 ∈ y.orders))) = true :=
    by decide +kernel
  have hc := of_decide_eq_true (List.all_eq_true.mp hall _ hm)
  change 34*b < 4*a ∨ a = 5 ∧ b = 1 ∧ d = 18 ∧ e = 12 ∧
    ((col L).rootMultiplicity 0 = 2 ∨ 2 ∈ Opposite.masses F) at hc
  obtain ⟨rfl,rfl,rfl,rfl,h₂'⟩ := hc.resolve_left (by omega)
  have hz : ∃ z : K, (col L).rootMultiplicity z = 2 := by
    rcases h₂' with h₀|h₀
    · exact ⟨_,h₀⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize (h₂.col_ne t.bp) ho h₀
    exact ⟨_,hx⟩
  obtain ⟨z,hz⟩ := hz
  exact split_five g t u h₂ hz (by omega) hi ht hv'

end Eight

theorem track5 (g : Routed P Q H z 2 3 99 33 24 9 3 1 3 2 8 ⟨99,33,[(⟨99,33,25,8,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 33 = 9+8*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl Eight.side_triple (by decide) (by decide)
    (by decide) (by decide) rfl (Eightfold.mark g.toBranch (by decide) (by decide)
      (by decide +kernel))

theorem track27 (g : Routed P Q H z 2 3 99 33 60 21 3 1 3 2 8 ⟨99,33,[(⟨99,33,13,4,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 33 = 21+4*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide)) (by decide) (by decide)
    (by decide) (by decide) rfl (Eightfold.mark g.toBranch (by decide) (by decide)
      (by decide +kernel))

end J2.ThreeNinetyEight
