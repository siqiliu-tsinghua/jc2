module

public import J2.TwoEightyEight.Eight
public import J2.Cluster.Normalized

/-! # The height 24 row with an intermediate triple at slope 16/5 -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

/-- At width five on the intermediate side the local double root
would have to contribute by index five, before its terminal index 13. -/
theorem split_five {i N : ℕ}
    (h : Chart P Q 2 3 24 11 3) (t : Tie P Q 2 3 3 5 1)
    (u : Cut 2 3 24 11 3 5 1 9 6) (g : Split P Q H 2 3 3 5 1)
    (hz : (col H).rootMultiplicity z = 2)
    (hi : 20 ≤ i) (hj : i ≤ 25) (hN : 121 < N)
    (hv : Value P Q 6 N i a) : a = 0 := by
  have hc := h.child t u g z hz (by decide)
  obtain ⟨B,W,hw,he⟩ := hv.next (by decide) t.ap t.bp t.first t.second
    (j := i-20) (M := 46) (by omega) (by omega)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hx (w : K) : (border B).rootMultiplicity w =
      2*(GD.unitLeading (col H)).rootMultiplicity w := by
    rw [hb,order_pow hm.ne_zero]
  have hz' : (GD.unitLeading (col H)).rootMultiplicity z = 2 :=
    (GD.unit_order (g.col_ne t.bp) z).trans hz
  have hz'' : (border B).rootMultiplicity z = 4 := by rw [hx,hz']
  have hv' := hw.select hz'' (by decide) (by decide) (by omega : i-20+2*(2*9) < 46)
    (h.focus_source t u) (by
      intro w hw _
      rw [hx]
      have ht := Cover.two_orders hm.ne_zero hw
      rw [hz',hd] at ht
      constructor
      · omega
      have := mul_nonpos_of_nonpos_of_nonneg (show (↑(2*9:ℕ):ℤ)+↑(i-20:ℕ)-↑(3*9:ℕ) ≤ 0 by omega)
        (Int.natCast_nonneg (2*(GD.unitLeading (col H)).rootMultiplicity w))
      omega)
  rw [he] at hv'
  obtain ⟨U,V,path,_,s⟩ := hc.forced (by decide +kernel)
    (by decide : Nat.Coprime 13 3) (by decide)
  exact (hv'.shifts (by decide) path).early (by decide) s.ap s.bp s.first s.second
    (by omega) (by decide)

theorem side_triple : SideVanish K 2 3 24 11 3 25 := by
  intro P Q k i N w hl hi ht h hv
  have hk := h.heavy
  have h₀ : k = 3 := by omega
  subst k
  obtain ⟨U,V,a,b,d,e,path,g,t,u,hs⟩ := h.resolve
  have hD := u.weight
  have he := u.source
  have hd := u.dp
  have hb := u.bp
  have hv' := hv.shifts (by decide) path
  by_cases hlt : b*i < 4*a
  · apply hv'.early (by decide) t.ap t.bp t.first t.second
    · omega
    have := Nat.mul_le_mul_left b (show 122 ≤ N by omega)
    omega
  have hle := Nat.mul_le_mul_left b hi
  rcases hs with h₁|⟨h₁,L,w,h₂⟩
  · omega
  obtain ⟨z,l,v,hz,_⟩ := g.descend t u h₁ w h₂
  have hu := Nat.le_of_dvd (by decide : 0 < 11*3-24) v.step
  have hb' : b = 1 := by omega
  subst b
  have hd' : d = 9 := by
    have : 6 ≤ d := by omega
    interval_cases d <;> first | rfl | exact absurd v.step (by decide)
  subst d
  have ha : a = 5 := by omega
  have he' : e = 6 := by omega
  subst a e
  have hl' : l = 2 := by have := v.heavy; have := v.smaller; omega
  exact split_five g t u w (hz.trans hl') (by omega) hi ht hv'

theorem fifth (g : Routed P Q H z 2 3 72 24 24 9 3 1 3 2 8
    ⟨72,24,[(⟨72,24,16,5,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 9+5*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl side_triple (by decide) (by decide) (by decide) (by decide)
    rfl (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.TwoEightyEight
