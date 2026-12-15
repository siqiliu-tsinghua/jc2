module

public import J2.NineBranches.Rows
public import J2.Residue.Two
public import J2.Residue.Lead
public import J2.Crossing.PowerColumn
public import J2.Quintic.Shift
public import J2.GD.Positive.Theta

/-! # A vanishing first weighted row truncates the orbit polynomial to an affine function -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f A B T S R : K[X]} {J z b : K}

theorem short (h : Face 3 4 3 19 9 P Q f J) (hf : f = X*(X^8-C b))
    (hb : 3*coeffX Q 1 = 4*f*coeffX P 1) (hv : AtIndex P (y K*Q) 27 128 1 0) :
    ∃ S : K[X], S.natDegree ≤ 15 ∧ X*(X^8-C b)^2 ∣ coeffX P 1-S := by
  obtain ⟨U,V,hw,he⟩ := hv
  have ht : x K ∣ y K*Q-P*vertical (X*f) := by
    apply x_dvd
    rw [map_sub,map_mul,map_mul,border_y,border_vertical,h.first,h.second]
    ring
  obtain ⟨T,hT⟩ := ht
  rw [← pow_one (x K)] at hT
  obtain ⟨R,u,_,_,hr,he',ht⟩ := hw.lead_coeff (by decide)
    (by rw [h.first,natDegree_pow,h.degree]) (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero) hT
  have hu : R.coeff 26 = 0 := (he' 26).trans (by rw [show 26 = 27-1 from rfl,he,zero_mul])
  have hd : R.natDegree ≤ 25 := by
    by_cases hn : R = 0
    · simp [hn]
    have hl : R.natDegree < 27 := (natDegree_lt_iff_degree_lt hn).mpr hr
    exact Nat.le_of_lt_succ (GD.degree_drop (by omega) hu (by decide))
  have ht' := congrArg (coeffX · 1) hT
  rw [coeffX_sub,← vertical_X,coeffX_vertical_mul,coeffX_mul_vertical,coeffX_of_pad] at ht'
  rw [← ht',h.first] at ht
  obtain ⟨W,hw⟩ := ht
  let S := coeffX P 1-3*X*(X^8-C b)^2*W
  have hS : X*f*S = C 3*R := by
    dsimp [S]
    rw [map_ofNat]
    rw [hf] at hb hw ⊢
    linear_combination 3*hw-X*hb
  refine ⟨S,?_,3*W,by dsimp [S]; ring⟩
  by_cases hs : S = 0
  · simp [hs]
  have hl := (congrArg natDegree hS).le.trans (natDegree_C_mul_le ..)
  rw [natDegree_mul (mul_ne_zero X_ne_zero h.monic.ne_zero) hs,
    natDegree_mul X_ne_zero h.monic.ne_zero,natDegree_X,h.degree] at hl
  omega

theorem reduce (hg : Grid P 13 8 (-351)) (hd : S.natDegree ≤ 15)
    (hs : X*(X^8-C b)^2 ∣ coeffX P 1-S) :
    ∃ a c : K, S = C c*X^8+C a := by
  obtain ⟨g,hg'⟩ : ∃ g : K[X], coeffX P 1 = expand K 8 g := by
    refine ⟨_,expand_contract_of_support (by decide) ?_⟩
    intro j hj
    rw [coeffX_coeff] at hj
    have hh := hg _ (MvPolynomial.mem_support_iff.mpr hj)
    rw [idx_left,idx_right] at hh
    omega
  let R := g % (X-C b)^2
  have hr : R.natDegree ≤ 1 := by
    have hd : ((X-C b)^2).natDegree = 2 := by rw [natDegree_pow,natDegree_X_sub_C]
    have := natDegree_mod_lt g (by rw [hd]; decide : ((X-C b)^2).natDegree ≠ 0)
    dsimp [R]; omega
  have he : (X^8-C b)^2 ∣ coeffX P 1 - expand K 8 R := by
    rw [hg',← map_sub]
    have ht : (X-C b)^2 ∣ g-R := by
      refine ⟨g / (X-C b)^2,?_⟩
      dsimp [R]
      linear_combination -(EuclideanDomain.mod_add_div g ((X-C b)^2))
    have ht' := map_dvd (expand K 8) ht
    simpa only [map_pow,map_sub,expand_X,expand_C] using ht'
  have h' : S = expand K 8 R := by
    have ht := dvd_sub he (dvd_of_mul_left_dvd hs)
    rw [sub_sub_sub_cancel_left] at ht
    by_contra hn
    have hl := (natDegree_le_of_dvd ht (sub_ne_zero.mpr hn)).trans (natDegree_sub_le _ _)
    rw [natDegree_pow,natDegree_X_pow_sub_C,natDegree_expand] at hl
    omega
  refine ⟨R.coeff 0,R.coeff 1,?_⟩
  conv_lhs => rw [h',eq_X_add_C_of_natDegree_le_one hr,map_add,map_mul,expand_X,expand_C,expand_C]

end J2.NineBranches
