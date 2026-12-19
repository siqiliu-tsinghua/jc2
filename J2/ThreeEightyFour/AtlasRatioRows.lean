module

public import J2.ThreeEightyFour.AtlasCore
import J2.Twisted.Raw
import J2.GD.Orders

/-! # A common divisibility test on the two outer rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem ratio_from_cube [IsAlgClosed K] (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : g.natDegree+1 ≤ f.natDegree) (hc : f^2 ∣ g^3)
    (ho : ∀ c, f.rootMultiplicity c ≤ 2+3*(X:K[X]).rootMultiplicity c) :
    ∃ e : K, e ≠ 0 ∧ X*g = C e*f := by
  refine Twisted.scalar_of_dvd (mul_ne_zero X_ne_zero hg) (GD.dvd_of_orders hf ?_) ?_
  · intro c
    obtain ⟨p,hp⟩ := hc
    have hne := pow_ne_zero 3 hg
    have he := congrArg (rootMultiplicity c) hp
    rw [order_pow hg,rootMultiplicity_mul (hp.symm.trans_ne hne),order_pow hf] at he
    rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hg)]
    have hh := ho c
    omega
  · rw [natDegree_mul X_ne_zero hg,natDegree_X]
    omega

theorem spike_limit (he : e ≠ 0) (d c : K) :
    (C e*spike d).rootMultiplicity c ≤ 2+3*(X:K[X]).rootMultiplicity c := by
  classical
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr he) (spike_ne d)),
    rootMultiplicity_C,spike,rootMultiplicity_mul (spike_ne _),order_pow X_ne_zero,
    rootMultiplicity_X_sub_C]
  split <;> omega

theorem bud_limit (hz : z ≠ 0) (hv : v ≠ 0) (hd : z ≠ v) (c : K) :
    (bud z v).rootMultiplicity c ≤ 2+3*(X:K[X]).rootMultiplicity c := by
  classical
  rw [bud_eq,order_pow (twig_ne _ _)]
  by_cases hc : c = 0
  · rw [hc,twig_order hz hd,row_order_zero,natTrailingDegree_X]
    decide
  rw [twig,rootMultiplicity_mul (twig_ne _ _),order_pow X_ne_zero,
    rootMultiplicity_eq_zero (by simp [IsRoot,hc] : ¬ (X:K[X]).IsRoot c),
    rootMultiplicity_mul (mul_ne_zero (X_add_C_ne_zero _) (X_add_C_ne_zero _)),
    show X+C z = X-C (-z) by rw [map_neg,sub_neg_eq_add],
    show X+C (z-v) = X-C (-(z-v)) by rw [map_neg,sub_neg_eq_add],
    rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
  have hh : -z ≠ -(z-v) := by
    intro h₀
    apply hv
    linear_combination -h₀
  split_ifs <;> first | decide | omega | grind

theorem border_degree (hp : Bound (dir 1 1) P n) : (border P).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [border_coeff]
  by_contra hn
  have hh := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hh
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Pieces.front_ratio (h : Pieces P Q S U V D z v d) :
    ∃ e : K, e ≠ 0 ∧ X*band hor (-3) U = C e*band hor (-4) S := by
  obtain ⟨t,ht,hs⟩ := h.s_lead
  apply ratio_from_cube _ h.u_nonzero
  · rw [hs,natDegree_C_mul ht,spike_degree]
    have hh : (band hor (-3) U).natDegree ≤ 3 := by
      apply band_le
      intro m _ hm
      rw [wt_inward] at hm
      omega
    omega
  · rw [h.lead_cube]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [hs]
    exact spike_limit ht d
  · rw [hs]
    exact mul_ne_zero (C_ne_zero.mpr ht) (spike_ne _)

end J2.ThreeEightyFour.Atlas
