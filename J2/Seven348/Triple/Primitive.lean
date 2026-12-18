module

public import J2.GD.Flux.TwoFactor
public import J2.GD.Flux.Top
public import J2.GD.Flux.LightOrder
public import J2.Seven348.Cleared.Clock

/-! # The first primitive at three sevenfold poles -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Cleared GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R Z : Plane K} {f M U B D E T G : K[X]} {z r J ε : K} {s : Finset K} {n i k : ℕ}

theorem first_dvd (h : Sites P Q R f J s M) : nodes s^12*M ∣ coeffX P 1 := by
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

omit [CharZero K] [IsAlgClosed K] in
theorem clock_coprime (h : 17*derivative T*M*G-T*derivative M*G-4*T*M*derivative G = 1) :
    IsCoprime T (derivative T*M) ∧ IsCoprime M (derivative M*T) := by
  constructor
  · refine ⟨-derivative M*G-4*M*derivative G,17*G,?_⟩
    linear_combination h
  refine ⟨17*derivative T*G-4*T*derivative G,-G,?_⟩
  linear_combination h

omit [IsAlgClosed K] in
theorem first_primitive (h : Sites P Q R f J s M)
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

theorem primitive (h : Sites P Q R f J s M) (hc : s.card = 3)
    (he : 17*derivative (nodes s)*M*G-nodes s*derivative M*G-4*nodes s*M*derivative G = 1) :
    ∃ U, U.natDegree ≤ 15 ∧ (twoFactor 2 9 1 (nodes s) M U).natDegree ≤ 8 ∧
      coeffX P 1 = nodes s^12*M*twoFactor 2 9 1 (nodes s) M U := by
  obtain ⟨D,hD⟩ := first_dvd h
  obtain ⟨U,rfl⟩ := first_primitive h he hD
  have hd := h.degree
  rw [h.factor,natDegree_mul ((nodes_monic s).pow _).ne_zero h.top.ne_zero,
    natDegree_pow,nodes_degree,hc] at hd
  have hl : (coeffX P 1).natDegree ≤ 47 := by
    apply Nat.le_of_lt_succ
    apply GD.degree_drop (h.table.monic.bound.horizontal_degree 1) _ (by decide)
    rw [coeffX_coeff,← slice_coeff,h.table.monic.top,coeff_one,ite_eq_right (by decide)]
  have hh : (twoFactor 2 9 1 (nodes s) M U).natDegree ≤ 8 := by
    by_cases hn : twoFactor 2 9 1 (nodes s) M U = 0
    · simp [hn]
    have hs := ((nodes_monic s).pow 12).ne_zero
    rw [hD,natDegree_mul (mul_ne_zero hs h.top.ne_zero) hn,
      natDegree_mul hs h.top.ne_zero,natDegree_pow,nodes_degree,hc] at hl
    omega
  exact ⟨U,twoFactor_bound (a := 2) (b := 9) (c := 1) (nodes_monic s).ne_zero h.top.ne_zero
    (by decide) (by rw [nodes_degree,hc]; omega) (by rw [nodes_degree,hc]; omega),hh,hD⟩

end J2.Seven348.Triple
