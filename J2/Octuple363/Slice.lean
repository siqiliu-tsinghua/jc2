module

public import J2.Octuple363.Board
public import J2.GD.Flux.Transport

/-! # Local division at a pair of distinct roots -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}

theorem row_dvd {d : ℤ} (hp : Bound (inward α β) P (-d))
    (h : ∀ j < m, (α:ℤ)*j+β*i < d) : X^m ∣ coeffX P i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have ht := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right,neg_le_neg_iff] at ht
  exact (h j hj).not_ge (by rwa [add_comm])

theorem row_bound {c : ℤ} (hp : Bound (inward α β) P (-((α:ℤ)*m+c)))
    (he : coeffX P i = X^m*g*f) (hg : g.eval 0 ≠ 0) :
    Bound (inward α β) (x K^i*vertical f) (-c) := by
  intro d hd
  have hn := MvPolynomial.mem_support_iff.mp hd
  rw [← idx_eta d,← entry,← slice_coeff,slice_x_pow_mul,slice_vertical,
    mul_comm,C_mul_X_pow_eq_monomial,coeff_monomial] at hn
  split at hn
  case isFalse => contradiction
  case isTrue hi =>
    rw [wt_inward,neg_le_neg_iff,← hi]
    by_contra! h
    have hu : X^(m+(d 1+1)) ∣ coeffX P i := by
      apply row_dvd hp
      intro j hj
      have hl : (α:ℤ)*j ≤ α*((m:ℤ)+d 1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg α)
      rw [mul_add] at hl
      omega
    rw [pow_add,he,mul_assoc] at hu
    have hc := coprime_linear hg
    rw [map_zero,sub_zero] at hc
    have hd' : X^(d 1+1) ∣ f :=
      hc.pow_left.dvd_of_dvd_mul_left
        ((mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hu)
    exact hn (X_pow_dvd_iff.mp hd' _ (by omega))

theorem last_step (hd : x K^i ∣ Q-P*U) (he : coeffX (Q-P*U) i = border P*f) :
    x K^(i+1) ∣ Q-P*(U+x K^i*vertical f) := by
  obtain ⟨R,hr⟩ := hd
  rw [hr,show coeffX (x K^i*R) i = coeffX R 0 from coeffX_pad R i 0,coeffX_zero] at he
  obtain ⟨S,hs⟩ := x_dvd (show border (R-P*vertical f) = 0 by
    rw [map_sub,he,map_mul,border_vertical,sub_self])
  refine ⟨S,?_⟩
  rw [mul_add,← sub_sub,hr,mul_left_comm P,← mul_sub,hs,pow_succ,mul_assoc]

end J2.Octuple363
