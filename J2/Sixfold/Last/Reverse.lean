module

public import J2.Sixfold.Frame

/-! # Two faces at the 11/5 split

At T = 0 keep W = T^5 z fixed.  The lower edge at the simple
child and the far end of the 11/5 edge survive a translation of
W by terms of order at least three in T.
-/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open MvPolynomial TwoRoots Cover OneForty

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {a t u c d J : K} {e : ℕ}

def w := mixed (-1) (-5)
def flip (e : ℕ) (P : Plane K) := reindex w (↑(e*4:ℕ)) 0 P
def drift (t c d : K) := y K - C t*x K^5 + C c*x K^4 + C d*x K^3
def moved (t c d : K) (e : ℕ) (P : Plane K) := subst (x K) (drift t c d) (flip e P)

theorem high (h : Double P e) : Bound w P (↑(e*4:ℕ)) := by
  intro m hm
  have hh := h.high _ hm
  rw [wt_dir] at hh
  rw [w,wt_mixed]
  omega

theorem entry_flip (h : Double P e) {i j : ℕ} (he : (5:ℤ)*i-j = ↑(e*4:ℕ)) :
    entry (flip e P) 0 i = entry P i j := by
  rw [entry,entry,flip]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := high h m hm
  rw [reindex_monomial,coeff_monomial,coeff_monomial]
  have ht : idx (↑(e*4:ℕ)-wt w m).toNat (m 0) = idx 0 i ↔ m = idx i j := by
    rw [idx_eq_iff]
    rw [w,wt_mixed] at hh ⊢
    constructor
    · rintro ⟨h₁,h₂⟩
      exact exp_ext (by rw [idx_left,h₂]) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [ht]

theorem entry_moved (h : Double P e) {i j : ℕ} (he : (5:ℤ)*i-j = ↑(e*4:ℕ)) :
    entry (moved t c d e P) 0 i = entry P i j := by
  have hb : border (moved t c d e P) = border (flip e P) := by
    simp [moved,drift,border_subst]
  rw [entry,← border_coeff,hb,border_coeff]
  exact entry_flip h he

theorem lower (h : Double P e) (t c d : K) :
    Bound (inward 3 1) (moved t c d e P) (-(↑(e*3:ℕ):ℤ)) := by
  have hb : Bound (inward 3 1) (flip e P) (-(↑(e*3:ℕ):ℤ)) := by
    intro m hm
    obtain ⟨l,hl,rfl⟩ := reindex_hit hm
    have hh := h.low _ hl
    rw [wt_dir] at hh
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (high h _ hl)),
      w,wt_mixed]
    omega
  apply hb.subst (bound_x _ _)
  exact (((bound_y _ _).sub ((((bound_x _ _).pow 5).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 4).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 3).C_mul _).mono (by decide))

theorem at_flip (h : Double P e) (f : K →+* L) {A : L} (ha : A ≠ 0) (B : L) :
    atPair f A B (flip e P) = A^(e*4) * atPair f ((A^5)⁻¹*B) A P := by
  rw [flip,P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he : A^(↑(e*4:ℕ)-wt w m).toNat = A^(e*4)*(((A^5)⁻¹)^(m 0)*A^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (high h m hm)),
      ← zpow_natCast _ (m 0),← zpow_natCast _ (m 1),← zpow_natCast _ 5,← zpow_neg,
      ← zpow_mul,← zpow_natCast _ (e*4),← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [w,wt_mixed]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

end J2.Sixfold.Last
