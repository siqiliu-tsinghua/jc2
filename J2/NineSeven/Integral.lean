module

public import J2.NineSeven.Group
public import J2.TwoThirtyOne.Single
public import J2.TwoFiftyTwo.Pair.Ordinary
public import J2.RatioMoment.Affine

/-! # Integral splits of the ninefold point, for both ratios -/

@[expose] public section
noncomputable section
namespace J2.NineSeven
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {b i j w L : ℕ}

open scoped Classical

namespace Block

theorem quintic (h : Block 3 2 3 2 5 P Q f J) (g : Parent 1 U V (P^2) Q) : False := by
  have hcard : (group f 5).card ≤ 1 := by
    have := group_bound f 5
    rw [h.degree] at this
    omega
  have hh : Child 1 15 200 (P^2) Q := by
    refine ⟨by decide,by decide,h.monic_power,h.size,?_⟩
    intro i hi q t hq ht _
    have hl : t ≤ 3 := by omega
    apply h.separate (w := 0) hcard (by decide) (by omega) (by omega) _ (by intros; omega)
    intro z hz
    exact h.direct (by decide) (by decide) (by decide +kernel) (by decide : Nat.Coprime 4 7)
      rfl (by omega) (by decide) hz
  have hv := h.separate (w := 2) (i := 4) (N := 200) hcard (by decide) (by decide)
    (by decide)
    (fun _ hz => h.direct (by decide) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 4 7) rfl (by decide) (by decide) hz)
    (fun _ hj => g.next hh (by decide) (by omega) (by omega))
  obtain ⟨x,hx⟩ := h.root
  apply TwoThirtyOne.fifth_test (h.toFace.translate x)
  · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hx]
  have ho : (border (P^2)).rootMultiplicity x = 30 := by rw [h.power,order_pow h.monic.ne_zero,hx]
  simpa only [map_pow,pow_one] using hv.at_order h.monic_power ho (by decide) 1

theorem two (h : Block 2 3 3 2 4 P Q f J) : Child 1 19 200 (P^3) Q := by
  have hc : (group f 4).card ≤ 2 := by
    have := group_bound f 4
    rw [h.degree] at this
    omega
  refine ⟨by decide,by decide,h.monic_power,h.size,?_⟩
  intro i hi q t hq ht htest
  have h₁ : t ≤ 4 := by omega
  by_cases h₂ : t < 4
  · apply h.separate (w := 0) hc (by decide) (by omega) (by omega) _ (by intros; omega)
    intro z hz
    exact h.direct (by decide) (by decide) (by decide +kernel) (by decide : Nat.Coprime 5 7)
      rfl (by omega) (by decide) hz
  apply h.separate (w := 1) hc (by decide) (by omega) (by omega) _
    (fun _ hj => htest _ le_rfl _ (by omega))
  intro z hz
  exact h.direct (by decide) (by decide) (by decide +kernel) (by decide : Nat.Coprime 5 7)
    rfl (by omega) (by decide) hz

theorem quartic (h : Block 2 3 3 2 4 P Q f J) (g : Parent 1 U V (P^3) Q) : False := by
  have ht (j : ℕ) (hj : j ≤ 4) : AtIndex (P^3) (y K^j*Q) 54 200 5 0 :=
    g.next h.two (by decide) (by omega) (by omega)
  by_cases hc : (group f 4).card ≤ 1
  · have hv := h.separate (w := 3) (i := 5) (N := 200) hc (by decide) (by decide)
      (by decide)
      (fun _ hz => h.direct (by decide) (by decide) (by decide +kernel)
        (by decide : Nat.Coprime 5 7) rfl (by decide) (by decide) hz)
      (fun _ hj => ht _ (by omega))
    obtain ⟨x,hx⟩ := h.root
    have ho : (border (P^3)).rootMultiplicity x = 24 := by rw [h.power,order_pow h.monic.ne_zero,hx]
    have hu := hv.at_order h.monic_power ho (by decide) 2
    rw [map_pow] at hu
    have ch := h.chart hx (by decide)
    obtain ⟨_,_,path,_,t⟩ := ch.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) rfl
    obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
    obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero x
    rw [hx] at hG
    have u := t.endForm ch path h.first h.second (h.centered x) hG (d := 1) rfl (by decide) rfl
    obtain ⟨T,hd,h₀,hdiv⟩ := hu.weighted_power_leading (p := 3) (m := 2*4)
      (by decide) t.ap t.bp t.first t.second (y_lead K 5 7 2) rfl (by decide) u.da
    exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 1)
      u.da u.db u.first u.second u.eqn (by norm_num [h.jn]) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) rfl (by decide) rfl hd (by simpa only [pow_one] using hdiv)
      (h₀.trans (zero_mul _))
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hc)
  obtain ⟨F,j,pair⟩ := TwoFiftyTwo.normalize h.toFace ((mem_group (by decide)).mp hx)
    ((mem_group (by decide)).mp hy) hne.symm
  have hb := sub_ne_zero.mpr hne.symm
  have ha := RatioMoment.affine (P := P) (Q := Q) (p := 1) (n := 3) (m := 54)
    (i := 5) (N := 200) (by decide)
    (by rw [pow_one]; exact RatioMoment.poly (by decide) h.monic_power h.size ht)
    (f := TwoTwentyEight.span K^2) (d := 4)
    (by rw [natDegree_pow,TwoTwentyEight.span_degree])
    x hb (inv_ne_zero (pow_ne_zero 18 hb)) ((y-x)^63)⁻¹
  rw [pow_one,TwoTwentyEight.span,map_pow,map_mul,map_sub,vertical_X,map_one] at ha
  have he : TwoThirtyOne.weight (0:K) 0 = (J2.y K*(J2.y K-1))^2 := by
    simp [TwoThirtyOne.weight,TwoThirtyOne.quad,sq]
  rw [← he] at ha
  obtain ⟨B,S,hs,hS⟩ := ha
  have hd := hs.border_of_degree (by decide) (pair.monic.pow 6)
    (by rw [natDegree_pow,pair.degree]) one_ne_zero (by rw [map_pow,pair.first,← pow_mul,map_one,one_mul])
  obtain ⟨v,hv,hv'⟩ := pair.opposite hs (by rw [hd,map_pow,pair.first,← pow_mul]) (by decide) hS
  exact pair.impossible (by decide) hv hv'

end Block

end J2.NineSeven
