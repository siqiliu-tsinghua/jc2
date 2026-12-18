module

public import J2.Seven360.Cap

/-! # First primitive and initial quotient without monicity in the outer variable -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348.Cleared Seven348.Triple GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R Z : Plane K} {f M U B D E T G : K[X]} {z r J ε : K} {s : Finset K} {n i k : ℕ}

theorem first_dvd (h : Sites 24 P Q f J s M) : nodes s^12*M ∣ coeffX P 1 := by
  by_cases he : coeffX P 1 = 0
  · rw [he]; exact dvd_zero _
  have hn := mul_ne_zero ((nodes_monic s).pow 12).ne_zero h.top.ne_zero
  apply GD.dvd_of_orders hn
  intro z
  rw [rootMultiplicity_mul hn,order_pow (nodes_monic s).ne_zero,nodes_order]
  split
  · rename_i hz
    rw [mul_one,rootMultiplicity_eq_zero (h.unit z hz),add_zero,le_rootMultiplicity_iff he]
    have hd := TwoTwentyEight.weight_dvd (k := 14) (h.tie hz).first (i := 1) (l := 12) (by decide)
    rw [coeffX_center] at hd
    obtain ⟨F,hF⟩ := hd
    have hh := congrArg (fun g : K[X] => g.comp (X-C z)) hF
    simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at hh
    exact ⟨_,hh⟩
  rename_i hz
  rw [mul_zero,zero_add]
  have hh := h.light z hz
  rw [h.factor,rootMultiplicity_mul (mul_ne_zero ((nodes_monic s).pow 7).ne_zero h.top.ne_zero),
    order_pow (nodes_monic s).ne_zero,nodes_order,ite_eq_right hz,mul_zero,zero_add] at hh
  by_cases hM : M.rootMultiplicity z = 0
  · simp [hM]
  have hF : (border P).rootMultiplicity z = 2 := by
    rw [h.first,order_pow h.monic.ne_zero,h.factor,
      rootMultiplicity_mul (mul_ne_zero ((nodes_monic s).pow 7).ne_zero h.top.ne_zero),
      order_pow (nodes_monic s).ne_zero,nodes_order,ite_eq_right hz]
    omega
  have ha := GD.light_first (E := 8) (F := 12) (c := 3) (z := z)
    (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
    (by decide) (by rw [hF]; decide) h.equation h.jn
  rw [hF,pow_two] at ha
  rw [show M.rootMultiplicity z = 1 by omega,le_rootMultiplicity_iff he,pow_one]
  exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero z)).mp ha

omit [IsAlgClosed K] in
theorem first_primitive (h : Sites 24 P Q f J s M)
    (he : 17*derivative (nodes s)*M*G-nodes s*derivative M*G-4*nodes s*M*derivative G = 1)
    (hd : coeffX P 1 = nodes s^12*M*D) : ∃ U, twoFactor 2 9 1 (nodes s) M U = D := by
  obtain ⟨t,S,_,g⟩ := inverseJet (by decide : 0 < 4) h.first 18
  obtain ⟨W,hw⟩ := g.first_shift (d := 2) (F := 12) (l := 17) h.monic.ne_zero
    (by decide) (by decide) h.equation
  obtain ⟨h₁,h₂⟩ := clock_coprime he
  apply GD.descend (e := 7) (n := t) (W := 8*nodes s*W) (nodes_monic s).ne_zero h.top.ne_zero
    h₁ h₂ (by decide) (by decide) (mul_ne_zero (by norm_num : (3:K) ≠ 0) h.jn)
  rw [pow_succ f t,hd,h.factor,derivative_mul,derivative_pow] at hw
  rw [twoFactor,derivative_mul,derivative_mul,derivative_ofNat]
  norm_num [map_ofNat,map_mul] at hw ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 19 (nodes_monic s).ne_zero)
    (pow_ne_zero 2 h.top.ne_zero))
  linear_combination hw

theorem primitive (hp : Moment.Box P 8 48) (h : Sites 24 P Q f J s M) (hc : s.card = 3)
    (he : 17*derivative (nodes s)*M*G-nodes s*derivative M*G-4*nodes s*M*derivative G = 1) :
    ∃ U, U.natDegree ≤ 15 ∧ (twoFactor 2 9 1 (nodes s) M U).natDegree ≤ 9 ∧
      coeffX P 1 = nodes s^12*M*twoFactor 2 9 1 (nodes s) M U := by
  obtain ⟨D,hD⟩ := first_dvd h
  obtain ⟨U,rfl⟩ := first_primitive h he hD
  have hd := h.degree
  rw [h.factor,natDegree_mul ((nodes_monic s).pow _).ne_zero h.top.ne_zero,
    natDegree_pow,nodes_degree,hc] at hd
  have hl := hp.right.horizontal_degree 1
  have hh : (twoFactor 2 9 1 (nodes s) M U).natDegree ≤ 9 := by
    by_cases hn : twoFactor 2 9 1 (nodes s) M U = 0
    · simp [hn]
    have hs := ((nodes_monic s).pow 12).ne_zero
    rw [hD,natDegree_mul (mul_ne_zero hs h.top.ne_zero) hn,
      natDegree_mul hs h.top.ne_zero,natDegree_pow,nodes_degree,hc] at hl
    omega
  exact ⟨U,twoFactor_bound (a := 2) (b := 9) (c := 1) (nodes_monic s).ne_zero h.top.ne_zero
    (by decide) (by rw [nodes_degree,hc]; omega) (by rw [nodes_degree,hc]; omega),hh,hD⟩

theorem early (h : Sites 24 P Q f J s M) :
    ∃ W, x K^2 ∣ Q-P*W := by
  obtain ⟨B,U,V,p⟩ := Moment.preparation (by rw [h.first]; exact h.monic.pow 2)
    (show (border P).natDegree = 48 by rw [h.first,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 100)
  suffices Moment.Quiet B (U*Q) 48 2 by
    obtain ⟨W,_,hw⟩ := p.clear (by decide) (by decide) this
    exact ⟨W,hw⟩
  have hs : PowerSource P Q 8 12 3 := by simpa using h.source.multiple 1
  apply p.charts (r := 21) (by decide : 2+2*8+1*48+21 ≤ 100) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 2) hs
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hz : z ∈ s
  · left
    rw [h.order _ hz] at ht
    subst k
    exact ⟨(h.tie hz).first,(h.tie hz).second,fun i hi => by omega⟩
  have := h.light _ hz
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

theorem initial (h₀ : (0:K) ∈ s) (h : Sites 24 P Q f J s M) (c : Clearing P Q Z s n)
    (hd : coeffX P 1 = nodes s^12*M*D) :
    coeffX Z 0 = nodes s^14*M ∧ 2*coeffX Z 1 = nodes s^12*D := by
  obtain ⟨W,hc⟩ := early h
  obtain ⟨hw,hs⟩ := GD.quotient_square (by decide : 0 < 4) (by decide : 0 < 2)
    h.monic.ne_zero (by rw [h.degree]; decide) h.first h.second (z := 0)
    (show x K^2 ∣ localJac 8 12 P Q by
      rw [show localJac 8 12 P Q = MvPolynomial.C J*x K^17 from h.equation]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) hc
    (by intro i hi hi' k; rw [h.order _ h₀]; omega)
  have ht : x K^2 ∣ Z-den s*W := by
    apply x_pow_cancel (P := P) (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
    rw [show P*(Z-den s*W) = den s*(Q-P*W)-(den s*Q-P*Z) by ring]
    exact (dvd_mul_of_dvd_right hc _).sub ((pow_dvd_pow _ (by decide : 2 ≤ 8)).trans c.relation)
  have he := coeffX_eq hs (by decide : 1 < 2)
  simp only [sq,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.reduceSub,coeffX_zero,hw] at he
  constructor
  · rw [coeffX_eq ht (by decide : 0 < 2),den,coeffX_vertical_mul,coeffX_zero,hw,h.factor]
    ring
  rw [coeffX_eq ht (by decide : 1 < 2),den,coeffX_vertical_mul]
  apply mul_left_cancel₀ h.top.ne_zero
  rw [hd,h.factor] at he
  linear_combination -he

end J2.Seven360
