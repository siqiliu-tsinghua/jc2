module

public import J2.Differential.Stage
public import J2.Differential.Orders
public import J2.Differential.Level
public import J2.Approx.Nonzero
public import J2.Approx.WeightedLift
public import J2.OneFifty.Endgame

/-! # The two root orders leave no room for a nonzero leading differential -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue CommonRow Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {z w J : K} {f g h : K[X]} {n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem no_third (hf : f ≠ 0) (hd : f.natDegree = 20)
    (hz : z ≠ 0) (ho : f.rootMultiplicity 0 = 8) (he : f.rootMultiplicity z = 12)
    (hw : w ≠ 0) (hw' : w ≠ z) : f.rootMultiplicity w = 0 := by
  have := three_orders hf hz hw'.symm hw.symm
  omega

theorem origin (h : Face 3 4 40 4 20 P Q f J) (ho : f.rootMultiplicity 0 = 8) :
    ∃ p : K[X], p.eval 0 = 0 ∧ Starts (translateY p P) 24 ∧
      Bound (inward 5 1) (translateY p P) (-120) := by
  have hs : Starts (center 0 Q) 32 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    (by rw [h.second,order_pow h.monic.ne_zero,ho])
  have he : localJac 160 120 Q P = x K^276 * MvPolynomial.C (-J) := by
    have hh := h.equation
    norm_num at hh
    rw [localJac_swap,hh,map_neg,mul_neg,mul_comm]
  obtain ⟨p,hp,_,hw⟩ := Light.unit_arc (E := 160) (F := 120) (a := 5) (c := 4)
    hs (by decide) rfl (by decide) he (by simpa using h.jn) (by decide +kernel)
  refine ⟨p,hp,?_,hw⟩
  exact Double.Column.starts (h.move hp).first h.monic.ne_zero ho

theorem at_origin {p : K[X]} (hp : p.eval 0 = 0) (hs : Starts (translateY p P) 24)
    (hb : Bound (inward 5 1) (translateY p P) (-120))
    (hi : n ≤ 40) (hr : PowerRow 3 P n g) : 16 ≤ g.rootMultiplicity 0 := by
  obtain ⟨T,U,ht,rfl⟩ := hr.repr
  have h' : PowerRow 3 (translateY p P) n (border U) := by
    refine ⟨hr.pos,hr.nz,translateY p T,translateY p U,?_,translateY_border hp U⟩
    rw [← map_pow,← map_sub,ht,map_mul,map_pow,translateY,subst_x]
  have := h'.initial_order (a := 5) (b := 1) (m := 8) (by decide) (by decide) hs hb (by decide)
  rw [row_order_zero]
  omega

theorem contradict (h : Face 3 4 40 4 20 P Q f J)
    (hz : z ≠ 0) (ho : f.rootMultiplicity 0 = 8) (he : f.rootMultiplicity z = 12)
    (ht : Bound (dir 1 2) P 120) : False := by
  have hs := heavy (h.chart he (by decide))
  obtain ⟨p,hp,hu,hb⟩ := origin h ho
  have hl : Level (dir 1 2) P (3*20) := ht
  obtain ⟨T,_,hw,hd⟩ := Approx.lift_bounded (l := 41) h.left h.monic.ne_zero h.degree
    h.first (by decide : (0:ℤ) ≤ 2) hl (by
      intro i L hi hr
      apply GD.dvd_of_orders (pow_ne_zero _ h.monic.ne_zero)
      intro v
      rw [order_pow h.monic.ne_zero]
      by_cases hv : v = 0
      · rw [hv,ho]
        exact at_origin hp hu hb (by omega) hr
      by_cases hv' : v = z
      · rw [hv',he]
        exact hs.lift hr (by omega)
      rw [no_third h.monic.ne_zero h.degree hz ho he hv hv']
      simp)
  obtain ⟨hne,hc⟩ := hs.detect hd
  obtain ⟨n,L,hL⟩ := First.exists_of_ne hne
  have hz' := hc hL
  have h₀ := arc_order (r := 3) (m := 8) (a := 5) (b := 1) hp hu (by decide) h.left
    hb hd (by decide) (by decide) hL
  obtain ⟨k,d,G,hG,hn,hd',⟨v,hv⟩,hr⟩ := Differential.test
    (l := 2) (E := 120) (F := 40) ht hw (by decide)
    (by rw [h.first,natDegree_pow,h.degree]) hL
  have ht' := Cover.two_orders hG hz
  have h₁ := hr 0
  have h₂ := hr z
  rw [h.first,order_pow h.monic.ne_zero,ho] at h₁
  rw [h.first,order_pow h.monic.ne_zero,he] at h₂
  rw [h.first,order_pow h.monic.ne_zero] at hv
  by_cases hv₀ : v = 0
  · rw [hv₀,ho] at hv
    omega
  by_cases hv₁ : v = z
  · rw [hv₁,he] at hv
    omega
  rw [no_third h.monic.ne_zero h.degree hz ho he hv₀ hv₁,mul_zero,mul_zero] at hv
  omega

end J2.Differential
