module

public import J2.Cover.Return

/-! # Reading a weight face from a rational substitution with two leading monomials -/

@[expose] public section
noncomputable section
namespace J2.Cover
open MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P U V T : Plane K} {a b : K}
  {w : Weight} {d n : ℤ} {i j : ℕ}

def probe (w : Weight) (d : ℤ) (P U V : Plane K) :=
  ∑ m ∈ P.support, x K^(d-wt w m).toNat * (C (P.coeff m)*U^(m 0)*V^(m 1))

def readAt (w : Weight) (P U V : Plane K) :=
  atPair (base K) (embed K (x K)^(-w 0)*embed K U) (embed K (x K)^(-w 1)*embed K V) P

theorem probe_at (hp : Bound w P d) (U V : Plane K) :
    embed K (probe w d P U V) = embed K (x K)^d * readAt w P U V := by
  conv_rhs => rw [readAt,P.as_sum,map_sum,Finset.mul_sum]
  rw [probe,map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hx := sx_ne K
  have he : embed K (x K)^(d-wt w m).toNat =
      embed K (x K)^d*((embed K (x K)^(-w 0))^(m 0)*(embed K (x K)^(-w 1))^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (hp m hm)),
      ← zpow_natCast _ (m 0),← zpow_natCast _ (m 1),← zpow_mul,← zpow_mul,
      ← zpow_add₀ hx,← zpow_add₀ hx]
    congr 1
    rw [wt_pair]
    ring
  rw [map_mul,map_pow,he,map_mul,map_mul,map_pow,map_pow,monomial_pair,map_mul,map_mul,
    map_pow,map_pow,at_C,at_x,at_y,mul_pow,mul_pow]
  simp only [base,RingHom.comp_apply]
  ring

theorem probe_coeff (hp : Bound w P d) (hw : w 0 ≠ 0)
    (hu : border U = Polynomial.C a) (hv : border V = Polynomial.C b*Polynomial.X)
    (he : wt w (idx i j) = d) :
    (border (probe w d P U V)).coeff j = entry P i j*a^i*b^j := by
  rw [probe,map_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single (idx i j)]
  · rw [map_mul,map_pow,he,sub_self,Int.toNat_zero,pow_zero,one_mul,map_mul,map_mul,
      map_pow,map_pow,border_C,hu,hv,idx_left,idx_right,mul_pow,← mul_assoc,
      ← map_pow,← map_pow,← map_mul,← map_mul,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    rfl
  · intro m hm hn
    rw [map_mul,map_pow,border_x]
    rcases (hp m hm).eq_or_lt with ht|ht
    · have hh : j ≠ m 1 := by
        intro h₁
        exact hn (exp_ext_weight (by decide : (1:Fin 2) ≠ 0) hw (ht.trans he.symm)
          (by rw [idx_right,h₁]))
      rw [ht,sub_self,Int.toNat_zero,pow_zero,one_mul,map_mul,map_mul,map_pow,map_pow,border_C,
        hu,hv,mul_pow,← mul_assoc,← map_pow,← map_pow,← map_mul,← map_mul,
        Polynomial.coeff_C_mul_X_pow,ite_eq_right hh]
    rw [zero_pow (by omega : (d-wt w m).toNat ≠ 0),zero_mul,Polynomial.coeff_zero]
  · intro hm
    rw [not_not.mp (mt mem_support_iff.mpr hm),map_zero,zero_mul,zero_mul,mul_zero,map_zero,
      Polynomial.coeff_zero]

theorem probe_clear (hp : Bound w P d) (hd : n ≤ d)
    (he : readAt w P U V = embed K (x K)^(-n)*embed K T) :
    probe w d P U V = x K^(d-n).toNat*T := by
  apply inj K
  rw [probe_at hp,he,map_mul,map_pow,← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr hd),← mul_assoc,← zpow_add₀ (sx_ne K),sub_eq_add_neg]

theorem probe_bound (hw : w 0 ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : border U = Polynomial.C a) (hv : border V = Polynomial.C b*Polynomial.X)
    (he : readAt w P U V = embed K (x K)^(-n)*embed K T) : Bound w P n := by
  by_cases hz : P = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨d,ht⟩ := top_exists w hz
  apply ht.bound.mono
  by_contra! hn
  obtain ⟨m,hm,hd⟩ := ht.realized
  have hc := probe_coeff ht.bound hw hu hv
    (show wt w (idx (m 0) (m 1)) = d by rw [idx_eta,hd])
  rw [probe_clear ht.bound hn.le he,map_mul,map_pow,border_x,zero_pow
    (by omega : (d-n).toNat ≠ 0),zero_mul,Polynomial.coeff_zero,entry,idx_eta] at hc
  exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hm) (pow_ne_zero _ ha))
    (pow_ne_zero _ hb) hc.symm

end J2.Cover
