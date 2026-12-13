module

public import J2.Normal
public import J2.Ratio

/-! # The first edge with strictly positive, unequal weights -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

/-- A face is nontrivial if it has two distinct supporting exponents. -/
def Wide {K : Type*} [CommRing K] (P : Plane K) : Prop :=
  ∃ m ∈ P.support, ∃ n ∈ P.support, m ≠ n

variable {K : Type*} [Field K] {P L : Plane K} {w : Weight} {a : ℤ}

theorem Wide.not_mono (h : Wide P) {i j : ℕ} (hm : MonoAt P i j) : False := by
  obtain ⟨m,h₁,n,h₂,hne⟩ := h
  exact hne ((hm.eq h₁).trans (hm.eq h₂).symm)

theorem Wide.ne (h : Wide P) : P ≠ 0 := by
  obtain ⟨m,hm,_⟩ := h
  exact support_nonempty.mp ⟨m,hm⟩

theorem not_wide_iff (hp : P ≠ 0) : ¬Wide P ↔ ∃ i j, MonoAt P i j := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := support_nonempty.mpr hp
    refine ⟨m 0,m 1,monoAt_of_unique hp fun n hn => ?_⟩
    rw [idx_eta]
    exact of_not_not fun he => h ⟨n,hn,m,hm,he⟩
  · rintro ⟨i,j,hm⟩ hw
    exact hw.not_mono hm

theorem eq_two_monomials {m n : Exponent} (hne : m ≠ n)
    (h : ∀ k ∈ P.support, k = m ∨ k = n) :
    P = monomial m (P.coeff m) + monomial n (P.coeff n) := by
  ext k
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_monomial]
  by_cases hm : m = k
  · subst k; simp [Ne.symm hne]
  by_cases hn : n = k
  · subst k; simp [hne]
  rw [ite_eq_right hm,ite_eq_right hn,add_zero]
  by_contra he
  exact (h k (mem_support_iff.mpr he)).elim (Ne.symm hm) (Ne.symm hn)

theorem positive_eq_xy (hx : 0 < w 0) (hy : w 0 < w 1) {m : Exponent}
    (he : wt w m = w 0 + w 1) (hn : m 1 ≠ 0) : m = idx 1 1 := by
  rw [wt_pair] at he
  have h₁ : (m 1 : ℤ) = 1 := by
    by_contra h
    have h₂ := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ m 1 by omega) (hx.trans hy).le
    have h₃ := mul_nonneg (Int.natCast_nonneg (m 0)) hx.le
    omega
  have h₀ : (m 0 : ℤ) = 1 := by
    apply mul_right_cancel₀ hx.ne'
    rw [h₁, one_mul] at he
    omega
  exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)

variable [CharZero K]

theorem Wide.not_xy (h : Wide P) (hh : IsWeightedHomogeneous w P a)
    (hw : w 0+w 1 ≠ 0) {c : K} (hj : jac P (C c * (x K * y K)) = P) : False := by
  obtain ⟨i,j,hm,_⟩ := monoAt_of_xy h.ne hh hw hj
  exact h.not_mono hm

theorem auxiliary_shape (hx : 0 < w 0) (hy : w 0 < w 1)
    (hh : IsWeightedHomogeneous w P a) (hw : Wide P)
    (hl : IsWeightedHomogeneous w L (w 0+w 1)) (hj : jac P L = P) :
    ∃ (k : ℕ) (b c : K), 1 < k ∧ (k:ℤ)*w 0 = w 1 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      L = C b * (x K * y K) + C c * x K ^ (k+1) := by
  have he : Eigen L := ⟨P,hw.ne,hj⟩
  have hn : L ≠ 0 := by
    intro h0
    exact he.ne_x_only (by rw [h0]; exact bound_zero _ _)
  have hex : ∃ m ∈ L.support, m 1 = 0 := by
    by_contra! hm
    have hmono : MonoAt L 1 1 := monoAt_of_unique hn fun m hmem =>
      positive_eq_xy hx hy (wt_eq_of_mem hl hmem) (hm m hmem)
    obtain ⟨c,_,rfl⟩ := hmono
    simp only [pow_one] at hj
    exact hw.not_xy hh (by omega) hj
  obtain ⟨m,hm,hzero⟩ := hex
  have hem := wt_eq_of_mem hl hm
  rw [wt_pair,hzero,Nat.cast_zero,zero_mul,add_zero] at hem
  let k := m 0 - 1
  have hgt : 2 < m 0 := by
    by_contra! hle
    have := mul_le_mul_of_nonneg_right (show (m 0 : ℤ) ≤ 2 by omega) hx.le
    omega
  have hk : m 0 = k+1 := by dsimp [k]; omega
  have hkw : (k:ℤ)*w 0 = w 1 := by
    rw [hk,Nat.cast_add_one,add_mul,one_mul] at hem
    omega
  have hshape : L = C (L.coeff (idx 1 1)) * (x K * y K) + C (L.coeff m) * x K^(k+1) := by
    have hne : idx 1 1 ≠ m := fun h => by rw [← h,idx_right] at hzero; contradiction
    have heq : ∀ n ∈ L.support, n = idx 1 1 ∨ n = m := by
      intro n hn
      by_cases h : n 1 = 0
      · have hen := wt_eq_of_mem hl hn
        rw [wt_pair,h,Nat.cast_zero,zero_mul,add_zero] at hen
        have := mul_right_cancel₀ hx.ne' (hen.trans hem.symm)
        exact Or.inr (exp_ext (by omega) (by omega))
      exact Or.inl (positive_eq_xy hx hy (wt_eq_of_mem hl hn) h)
    simpa [monomial_pair,hzero,hk] using eq_two_monomials hne heq
  refine ⟨k,_,_,by omega,hkw,?_,mem_support_iff.mp hm,hshape⟩
  apply eigen_xy_xpow k
  rwa [← hshape]

/-- The edge vanishes along a shear and is nonzero along the X-axis. -/
theorem positive_edge (hx : 0 < w 0) (hy : w 0 < w 1)
    (hh : IsWeightedHomogeneous w P a) (hw : Wide P) (h : HasAux w P) :
    ∃ (k : ℕ) (e : K), 1 < k ∧ (k:ℤ)*w 0 = w 1 ∧ e ≠ 0 ∧
      subst (x K) 0 P ≠ 0 ∧ subst (x K) (-(C e * x K ^ k)) P = 0 := by
  obtain ⟨L,hl,hj⟩ := h
  obtain ⟨k,b,c,hk,hkw,hb,hc,hL⟩ := auxiliary_shape hx hy hh hw hl hj
  let e := c/b
  have he : e ≠ 0 := div_ne_zero hc hb
  let V := y K - C e * x K ^ k
  have hnon := (map_ne_zero_iff (subst (x K) V) (auto_shear e k).1).mpr hw.ne
  have hhom := homogeneous_subst hh (isWeightedHomogeneous_X K w 0) (isHom_shear e hkw)
  have hJ := jac_subst (x K) V P L
  rw [hj,show jac (x K) V = 1 from jac_shear e k, mul_one,hL,
    show subst (x K) V _ = _ from shear_xy_xpow c k hb] at hJ
  obtain ⟨i,j,hm,_⟩ := monoAt_of_xy hnon hhom (by omega) hJ
  obtain ⟨d,hd,hd'⟩ := hm
  have hinv : P = C d * (x K^i * (y K + C e * x K^k)^j) := by
    have hg := congrArg (subst (x K) (y K + C e * x K ^ k)) hd'
    rw [subst_subst] at hg
    simpa [V] using hg
  have hj' : j ≠ 0 := by
    intro hz
    rw [hz] at hinv
    exact hw.not_mono (i := i) (j := 0) ⟨d,hd,by simpa using hinv⟩
  refine ⟨k,e,hk,hkw,he,?_,?_⟩
  · rw [hinv]
    simp [hd,he,X_ne_zero,x]
  · rw [hinv]
    simp [hj']

end J2
