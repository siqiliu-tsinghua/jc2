module

public import J2.Twelve375.Axis
public import J2.Residue.Unpad
public import J2.Poles.Leading

/-! # The central bound and the identity over the degree-five cover -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open Polynomial Poles Residue
open scoped Classical

open Cluster
variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

def raw (k : ℕ) (P : Plane K) :=
  reindex (dir 1 6) (↑(18*k:ℕ)) 1 (turn (↑(15*k:ℕ)) P)

theorem Window.inner_bound (h : Window P k z) : Bound (inward 4 3) P (-↑(44*k:ℕ)) := by
  intro d hd
  have hh := h.slope _ hd
  rw [wt_inward] at hh
  have hw : entry (focus 6 5 (12*k) P) (5*d 0+6*d 1-72*k) (d 1) ≠ 0 := by
    have hs : Bound (inward (↑(6:ℕ)) (↑(5:ℕ))) P (-(↑(72*k:ℕ))) := h.slope
    have he := zoom_eq hs
    rw [show (↑(72*k:ℕ):ℤ) = (↑(6:ℕ):ℤ)*(↑(12*k:ℕ):ℤ) by omega] at he
    rw [← entry_pad _ _ _ (72*k)]
    change entry (x K^(72*k)*reindex (inward (↑(6:ℕ)) (↑(5:ℕ)))
      (-((↑(6:ℕ):ℤ)*(↑(12*k:ℕ):ℤ))) 1 P) _ _ ≠ 0
    rw [← he,Nat.sub_add_cancel (by omega : 72*k ≤ 5*d 0+6*d 1),entry_zoom _ (by decide),entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  have ht := h.inner _ (MvPolynomial.mem_support_iff.mpr hw)
  rw [wt_inward,idx_left,idx_right] at ht
  rw [wt_inward]
  omega

theorem Window.raw_bound (h : Window P k z) :
    Bound (inward 2 1) (raw k P) (-↑(2*k:ℕ)) := by
  intro d hd
  obtain ⟨m,hm,rfl⟩ := reindex_hit hd
  obtain ⟨u,hu,rfl⟩ := turn_hit hm
  have ht := h.total _ hu
  have he := h.inner_bound _ hu
  rw [wt_ordinary,degree_pair] at ht
  rw [wt_inward] at he
  rw [wt_inward,idx_left,idx_right,wt_dir,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

theorem Window.raw_zero (h : Window P k z) (hk : 0 < k) :
    entry (raw k P) (2*k) 0 = 0 := by
  by_contra hn
  obtain ⟨m,hm,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  obtain ⟨u,hu,rfl⟩ := turn_hit hm
  have ht := h.total _ hu
  rw [wt_ordinary,degree_pair] at ht
  rw [idx_eq_iff,wt_dir,idx_left,idx_right,wt_ordinary,degree_pair] at he
  omega

theorem Window.cover (h : Window P k z) :
    subst (x K*y K) (y K^5) (raw k P) = y K^(3*k)*focus 6 5 (12*k) P := by
  rw [raw,focus,P.as_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := h.total _ hd
  have he := h.slope _ hd
  rw [wt_ordinary,degree_pair] at ht
  rw [wt_inward] at he
  rw [turn_monomial,reindex_term,reindex_term,map_mul,map_mul,map_pow,map_pow,subst_C,
    subst_x,subst_y,wt_dir,idx_left,idx_right,wt_ordinary,degree_pair,wt_inward]
  let i := 5*d 0 + 6*d 1 - 72*k
  let j := 15*k-(d 0+d 1)
  have h₁ : ((↑(18*k:ℕ):ℤ) - (d 0*1 +
      (↑((↑(15*k:ℕ):ℤ)-↑(d 0+d 1:ℕ)).toNat:ℤ)*6)).toNat = i := by dsimp [i]; omega
  have h₂ : (-((↑(6:ℕ):ℤ)*↑(12*k:ℕ))- -(↑(5:ℕ)*↑(d 0)+(↑(6:ℕ):ℤ)*↑(d 1))).toNat = i := by
    dsimp [i]; omega
  have h₃ : i + 5*j = 3*k + d 1 := by dsimp [i,j]; omega
  rw [h₁,h₂,show ((↑(15*k:ℕ):ℤ)-↑(d 0+d 1:ℕ)).toNat = j by dsimp [j]; omega,
    mul_pow,← pow_mul,mul_assoc (x K^i),← pow_add,h₃,pow_add]
  ring

theorem Window.raw_ne (h : Window P k z) : border (raw k P) ≠ 0 := by
  have hs : Bound (inward (↑(6:ℕ)) (↑(5:ℕ))) P (-((↑(6:ℕ):ℤ)*(↑(12*k:ℕ):ℤ))) :=
    h.slope.mono (by omega)
  have ht := hs.initial_top (by decide)
  have hn : border (focus 6 5 (12*k) P) ≠ 0 := by
    intro he
    change (border (focus 6 5 (12*k) P)).coeff _ = _ at ht
    rw [he,coeff_zero,border_coeff] at ht
    exact MvPolynomial.mem_support_iff.mp h.leading.mem ht.symm
  intro he
  obtain ⟨T,hT⟩ := x_dvd he
  have he' := congrArg border h.cover
  rw [hT,map_mul,subst_x,map_mul,map_mul,border_x,zero_mul,zero_mul,map_mul,map_pow,border_y] at he'
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hn he'.symm

end J2.Twelve375
