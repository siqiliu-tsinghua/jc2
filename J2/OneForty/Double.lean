module

public import J2.OneForty.Positions

/-! # The two double roots have equal cubic invariants and opposite residues -/

@[expose] public section
noncomputable section
namespace J2.OneForty
open Polynomial Cover Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q B R H : Plane K}
  {f L g t : Polynomial K} {J a z v : K}

abbrev Double (P Q : Plane K) (f : Polynomial K) (J : K) := Data 3 5 7 5 2 P Q f J

theorem single (h : Double P Q f J) (ha : f.rootMultiplicity a = 2)
    (hf : f = (X-C a)^2*g) (hu : g.eval a ≠ 0)
    (hv : Value (center a P) (center a Q) 6 80 17 v) :
    15*v^3*(g.eval a)^2 = -8*J := by
  have hh := h.chart ha (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Poles.double_value hh h.axis.first h.axis.second _ (by decide) rfl rfl
    (by decide +kernel) (by decide) hf hu hv
  rw [center,localJac_subst_y,h.axis.equation]
  simp [y]

theorem no_rest (h : Double P Q f J)
    (ho : Orbits f L 2 1) (hl : L.natDegree = 3)
    (ha : f.rootMultiplicity a = 2) (ha₀ : a ≠ 0)
    (hp : Piece P Q B R 9 80) (hb : border B = t^3) (ht : t.Monic)
    (hu : t.eval a ≠ 0) (hv : t.eval (-a) ≠ 0) :
    entry R 17 8 = 0 := by
  by_contra hn
  obtain ⟨w,k,_,_,hk,_,htw,hfw,hW,hB,hr⟩ :=
    hp.local_pole (by decide) (by decide : 17 < 80) hn
  rw [hb,order_pow ht.ne_zero] at htw
  rw [h.axis.first,order_pow h.monic.ne_zero] at hfw
  have hw : w^2 ≠ a^2 := by
    intro hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl|rfl
    · rw [rootMultiplicity_eq_zero hu] at htw; omega
    · rw [rootMultiplicity_eq_zero hv] at htw; omega
  have hk' : k ≤ 3 := by
    by_cases hz : w = 0
    · rw [hz,ho.order_zero] at hfw; omega
    have := ho.other_order ha ha₀ hz hw
    omega
  have hj : Source P Q 21 35 5 := ⟨J,h.axis.equation⟩
  have := hW.weight hk hB (by decide : 17+2*21 < 80) hr (hj.centered w) (by omega)
  omega

theorem impossible (h : Double P Q f J) (ho : Orbits f L 2 1) (hl : L.natDegree = 3)
    (ha : f.rootMultiplicity a = 2) (ha₀ : a ≠ 0) : False := by
  obtain ⟨R,hR⟩ := table h.first_monic (by decide) (by decide : 0 < 1)
    (diag h.first) (n := 35) (diag h.second)
  have hn : entry R 17 (3*7-1) = 0 := by
    by_contra hn
    have hw := hR.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    norm_num [wt_dir] at hw
  obtain ⟨g,U,V,v,gm,gd,gu,hg,hV,e₁,hv₁,he⟩ := (hR.forward 80).at_root h.axis.first
    h.monic h.degree ha (by decide) (by decide) (by decide) (by decide : 17 < 80)
  have hw : f.rootMultiplicity (-a) = 2 := (odd_order h.monic.ne_zero h.odd a).trans ha
  have hne : -a ≠ a := by
    intro he
    have h₀ : (2:K)*a = 0 := by linear_combination -he
    exact mul_ne_zero (by norm_num) ha₀ h₀
  have hg' : g.rootMultiplicity (-a) = 2 := by
    rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) gm.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hne]),zero_add] at hw
    exact hw
  obtain ⟨t,U',V',v',tm,_,tu,ht,hV',e₂,hv₂,he'⟩ := hV.at_root e₁
    gm gd hg' (by decide) (by decide) (by decide) (by decide : 17 < 80)
  have ht' : t.eval a ≠ 0 := by
    intro h₀
    apply gu
    rw [ht,eval_mul,h₀,mul_zero]
  have hv := no_rest h ho hl ha ha₀ hV' e₂ tm ht' tu
  rw [hn,he',show entry V' 17 (3*(7-2-2)-1) = 0 from hv,add_zero] at he
  have hneg : v' = -v := by linear_combination -he
  have h₁ := single h ha hg gu hv₁
  have ht₂ := odd_factor h.odd hg
  have hu : (-g.comp (-X)).eval (-a) = -g.eval a := by simp
  have h₂ := single h hw ht₂ (by rw [hu]; exact neg_ne_zero.mpr gu) hv₂
  rw [hu,hneg] at h₂
  exact h.axis.jn (by linear_combination (h₁+h₂)/16)

theorem exclude84 (h : Branch P Q H z 28 3 5 21 7 7 2 7 5 2) : False := by
  obtain ⟨_,_,_,_,_,_,hd,ha,hz,_,hl,ho⟩ := profile h (by decide)
  exact impossible hd ho hl hz ha

end J2.OneForty
