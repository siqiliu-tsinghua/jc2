module

public import J2.PowerTrace.Side
public import J2.PowerTrace.Split
public import J2.PowerTrace.Sparse
public import J2.TwoForty.Ninth
public import J2.Path.Apply
public import J2.OneFortyFour.Column
public import J2.Poles.SwapPower
public import J2.Cover.Recover
public import J2.Residue.FirstIndex
public import J2.Residue.RootSum
public import J2.PowerTrace.Budget
public import J2.FiveOrbit.Weight

/-! # Selecting the pair of conjugate septuple roots on the side of slope five -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
    {U V R G : Plane K} {f g : K[X]} {J L a b v : K} {i : ℕ}

open scoped Classical

namespace Seven

theorem early (h : Face 3 4 5 3 15 P Q f J)
    (hm : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7)
    (hi : i < 10) (hv : AtIndex Q (P^2) (4*15) 100 i v) : v = 0 := by
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.second])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp ht
  have h₀ := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  rcases hm t with hl|hh
  · rw [show f.rootMultiplicity t = 1 by omega] at h₀
    obtain ⟨_,_,hu,hb,hr⟩ := h₀
    by_contra hn
    have := hu.power_weight (by decide) hb (by omega : i+2*20 < 100) (hr.trans_ne hn)
      ((h.source.swap.power 2).centered t) (by decide)
    omega
  have hc := h.chart hh (by decide)
  obtain ⟨_,_,path,_,u⟩ := hc.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  rw [hh,map_pow] at h₀
  exact h₀.early (by decide) u.ap u.bp u.second (u.first.inward_power 2) (by omega) (by decide)

theorem select (h : Face 3 4 40 4 20 P Q f J) (ho : f.rootMultiplicity 0 = 15)
    (hi : i ≤ 85) (hv : AtIndex Q (G*P^2) 80 500 i v) :
    Value Q (G*P^2) 60 500 i v := by
  obtain ⟨B,W,hp,rfl⟩ := hv
  have hb := hp.border_of_degree (by decide) (h.monic.pow 4)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.second])
  have hm (t : K) : (border B).rootMultiplicity t = 4*f.rootMultiplicity t := by
    rw [hb,order_pow h.monic.ne_zero]
  have hs : PowerSource Q (G*P^2) 160 240 4 := ⟨_,120,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  have ht := hp.select_power (z := 0) (k := 60) (by rw [hm,ho]) (by decide) (by decide)
    (i := i) (by omega) hs (by
      intro t hn _
      have hl := Cover.two_orders h.monic.ne_zero hn
      rw [h.degree,ho] at hl
      rw [hm]
      constructor
      · omega
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (show (↑(160:ℕ):ℤ)+i-↑(240:ℕ) ≤ 5 by omega) (Int.natCast_nonneg _)) (by omega))
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  rw [hc] at ht
  exact ht

open Cluster

theorem transfer (h : Data 3 4 40 4 20 6 P Q R f J) (ho : f.rootMultiplicity 0 = 15)
    (hp : Bound (inward 5 2) P (-225)) (hq : Bound (inward 5 2) Q (-300))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h' : Face 3 4 5 3 15 (MvPolynomial.C a*focus 5 2 45 P)
      (MvPolynomial.C b*focus 5 2 60 Q) g L)
    (hm : ∀ t : K, g.rootMultiplicity t ≤ 1 ∨ g.rootMultiplicity t = 7) :
    AtIndex (MvPolynomial.C b*focus 5 2 60 Q)
      (y K*(MvPolynomial.C a*focus 5 2 45 P)^2) 60 100 10 0 := by
  have hu : Bound (inward ↑(5:ℕ) ↑(2:ℕ)) P (-((↑(5:ℕ):ℤ)*↑(45:ℕ))) := hp
  have hv : Bound (inward ↑(5:ℕ) ↑(2:ℕ)) Q (-((↑(5:ℕ):ℤ)*↑(60:ℕ))) := hq
  have he (i : ℕ) (hi : i ≤ 82) (v : K) (t : AtIndex Q (P^2) 80 500 i v) : v = 0 := by
    have hh := select h.toFace ho (by omega : i ≤ 85) (show AtIndex Q (1*P^2) 80 500 i v
      by rwa [one_mul])
    rw [one_mul] at hh
    by_cases hx : 2*i+5*59 < 5*90
    · exact hh.early (by decide) (by decide) (by decide) hv (hu.inward_power 2) hx (by decide)
    let j := 2*i+5*59-5*90
    have ht : AtIndex (focus 5 2 60 Q) (focus 5 2 (2*45) (P^2)) 60 100 j v :=
      hh.next (by decide) (by decide) (by decide) hv (hu.inward_power 2)
        (by unfold j; omega) (by decide)
    rw [hu.focus_power] at ht
    have hw := ht.scale hb (a^2)
    rw [map_pow,← mul_pow] at hw
    exact (mul_eq_zero.mp (early h' hm (by unfold j; omega) hw)).resolve_left
      (div_ne_zero (pow_ne_zero 2 ha) hb)
  obtain ⟨_,t⟩ := h.swap_table (by decide) (by decide) 1
  rw [pow_one,mul_one] at t
  obtain ⟨_,u,hr,hc⟩ := MomentOrder.reverse_ratio t (by decide) (by decide) h.source.swap
    (by decide) (E' := 320) rfl (F' := 240) rfl (by decide) (by decide : 0 < 1) 2
  rw [pow_one,one_mul] at u
  rw [pow_one,one_mul,one_mul] at hr
  rw [one_mul,one_mul] at hc
  have ht : AtIndex Q (vertical X*P^2) 80 500 85 0 := by
    refine MomentOrder.reverse_test u (by decide) (by decide) hr
      (E := 160) rfl (F := 240) rfl hc natDegree_X monic_X (by decide) ?_
    intro k hk i hi
    obtain rfl : k = 0 := by omega
    exact ⟨1,monic_one,natDegree_one,fun v hw => he i (by omega) v (by simpa using hw)⟩
  rw [vertical_X,← pow_one (y K)] at ht
  have hw := select h.toFace ho (by decide) ht
  have hz : AtIndex (focus 5 2 60 Q) (focus 5 2 (1+2*45) (y K^1*P^2)) 60 100 10 0 :=
    hw.next (by decide) (by decide) (by decide) hv (hu.ypow_mul 1 2) rfl (by decide)
  rw [hu.focus_ypow_mul,pow_one] at hz
  rw [mul_pow,mul_left_comm (y K),← map_pow]
  exact hz.scale_zero hb _

end Seven

theorem septuples (g : Routed P Q H z 3 4 60 20 35 15 5 2 5 3 7
    ⟨60,10,[(⟨60,20,5,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨T,l,s⟩ := hp.head.realize
  change PositiveSide P Q T 3 4 80 60 20 35 15 5 1 l 40 4 at s
  have h := g.toBranch
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  have hm (t : K) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 7 := by
    by_cases ht : t = 0
    · subst t; omega
    by_cases he : t^2 = a^2
    · exact .inr (ho t he)
    have := hl t ht he
    omega
  obtain ⟨α,β,R,J,ha',hb',hf⟩ := s.full_coordinates (γ := 6) rfl rfl (by decide)
  obtain ⟨p,q,L,hu,hv,hg⟩ := Cover.face_coordinates h
  have hU : Bound (mixed 5 1) P ↑(3*40:ℕ) := s.first.bound
  have hV : Bound (mixed 5 1) Q ↑(4*40:ℕ) := s.second.bound
  obtain ⟨hP,hP'⟩ := hU.cover_gap α (v := 2) (w := 5) (d := 5) (F := 15) (m := 45)
    h.leading_left.bound rfl rfl
  obtain ⟨hQ,hQ'⟩ := hV.cover_gap β (v := 2) (w := 5) (d := 5) (F := 20) (m := 60)
    h.leading_right.bound rfl rfl
  have hh : (GD.unitLeading (col T)).rootMultiplicity 0 = 15 := by
    rw [GD.unit_order s.col_ne,s.col_zero]
  have ht := Seven.transfer hf hh hP hQ (div_ne_zero hu ha') (div_ne_zero hv hb')
    (g := GD.unitLeading (col H)) (L := L) (by
      unfold Cluster.focus
      erw [hP',hQ']
      rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,div_mul_cancel₀ _ ha',div_mul_cancel₀ _ hb']
      exact hg) hm
  unfold Cluster.focus at ht
  erw [hP',hQ'] at ht
  rw [← mul_assoc (MvPolynomial.C (p/α)),← mul_assoc (MvPolynomial.C (q/β)),
    ← map_mul,← map_mul,div_mul_cancel₀ _ ha',div_mul_cancel₀ _ hb'] at ht
  obtain ⟨B,W,hw,he⟩ := ht
  have hb := hw.border_of_degree (by decide) (hg.monic.pow 4)
    (by rw [natDegree_pow,hg.degree]) one_ne_zero (by rw [map_one,one_mul]; exact hg.second)
  have hc := Cover.from_mixed h.edge.pos h.leading_right.bound q
  have hd := ((Cover.from_mixed h.edge.pos h.leading_left.bound p).pow 2).weight h.edge.pos 1
  rw [pow_one] at hd
  refine TwoForty.two_seven hg border_y hw (hb.trans hg.second.symm) he hc ?_
    ha ho hl h₀ (by omega)
  intro t ht
  have hh' : t^35 = t^29 := by
    rw [show 35 = 29+2*3 by decide,pow_add,pow_mul,ht,one_pow,mul_one]
  rw [← hh']
  exact hd t ht

end J2.ThreeTwentyThree
