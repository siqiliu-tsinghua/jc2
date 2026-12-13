module

public import J2.Direct.Outer

/-! # Reversal of the triple family and the two extreme coefficients -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Direct
open Triple (Ridge ridge_of reverse_corner)

variable {K : Type*} [Field K] {P Q : Plane K} {α p q J : K} {r s k e : ℕ}

abbrev high (k : ℕ) := dir (↑k) (↑(4*k+1:ℕ))

theorem reverse_bound (hs : s = 3*k+1) (hp : Bound ordinary P (↑(e*4:ℕ)))
    (hl : Bound (inward (↑(4*k+1:ℕ)) s) P (-(↑(4*k+1:ℕ)*↑(e*3:ℕ)))) :
    Level (high k) (turn (↑(e*4:ℕ)) P) e := by
  intro d hd
  obtain ⟨n,hn,rfl⟩ := turn_hit hd
  have ht := hl n hn
  rw [wt_inward,hs] at ht
  rw [wt_dir,idx_left,idx_right,high,dir_one,Int.toNat_of_nonneg (sub_nonneg.mpr (hp n hn)),
    wt_ordinary,degree_pair]
  push_cast at ht ⊢
  linear_combination ht

theorem reverse_ij {d : Exponent} (hs : s = 3*k+1) (hp : Bound ordinary P (↑(e*4:ℕ)))
    (hl : Bound (inward (↑(4*k+1:ℕ)) s) P (-(↑(4*k+1:ℕ)*↑(e*3:ℕ))))
    (hd : d ∈ (turn (↑(e*4:ℕ)) P).support) :
    ∃ j : ℤ, 0 ≤ j ∧ (d 0:ℤ)+d 1+j = ↑(e*4:ℕ) ∧ (s:ℤ)*d 1 ≤ e+(k:ℤ)*j := by
  obtain ⟨n,hn,rfl⟩ := turn_hit hd
  have ht := hl n hn
  rw [wt_inward,hs] at ht
  refine ⟨n 1,Int.natCast_nonneg _,?_⟩
  rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp n hn)),wt_ordinary,
    degree_pair,hs]
  push_cast at ht ⊢
  exact ⟨by omega,by linear_combination ht⟩

theorem first_ridge (h : Family k r s) (hp : Bound ordinary P (↑(r*4:ℕ)))
    (hl : Bound (inward (↑(4*k+1:ℕ)) s) P (-(↑(4*k+1:ℕ)*↑(r*3:ℕ)))) :
    Ridge (turn (↑(r*4:ℕ)) P) (r*4-2) := by
  have hr := h.left
  have hs := h.right
  have hk := h.pos
  apply ridge_of
  intro d hd
  obtain ⟨j,hj,hx,hy⟩ := reverse_ij hs hp hl hd
  by_cases h₀ : (2:ℤ)*d 1 ≤ j
  · omega
  have h₁ := mul_le_mul_of_nonneg_left (show j+1 ≤ 2*(d 1:ℤ) by omega) (Int.natCast_nonneg s)
  rw [hr,hs] at hy
  rw [hs] at h₁
  push_cast at h₁ hy
  have h₂ : j ≤ 1 := by
    by_contra! ht
    nlinarith
  have h₃ : (d 1:ℤ) < 2 := by
    by_contra! ht
    nlinarith
  have h₄ : j ≠ 0 := by
    intro he
    rw [he,mul_zero,add_zero] at hy
    have : (1:ℤ) ≤ d 1 := by omega
    nlinarith
  omega

theorem second_ridge (h : Family k r s) (hp : Bound ordinary Q (↑(s*4:ℕ)))
    (hl : Bound (inward (↑(4*k+1:ℕ)) s) Q (-(↑(4*k+1:ℕ)*↑(s*3:ℕ)))) :
    Ridge (turn (↑(s*4:ℕ)) Q) (s*4-1) := by
  have hs := h.right
  apply ridge_of
  intro d hd
  obtain ⟨j,hj,hx,hy⟩ := reverse_ij hs hp hl hd
  by_cases h₀ : (2:ℤ)*d 1 ≤ j+1
  · omega
  have h₁ := mul_le_mul_of_nonneg_left (show j+2 ≤ 2*(d 1:ℤ) by omega) (Int.natCast_nonneg s)
  rw [hs] at h₁ hy
  push_cast at h₁ hy
  have h₂ : j = 0 := by nlinarith
  rw [h₂,mul_zero,add_zero] at hy
  have := le_of_mul_le_mul_left (hy.trans_eq (mul_one _).symm) (by positivity)
  omega

structure Frame (k r s : ℕ) (P Q : Plane K) (J : K) : Prop where
  family : Family k r s
  jn : J ≠ 0
  source : localJac (↑(r*4:ℕ)) (↑(s*4:ℕ)) P Q = C J * (x K^((r+s)*4-3) * y K)
  highP : Level (high k) P r
  highQ : Level (high k) Q s
  first : idx 0 r ∈ P.support
  second : idx 0 s ∈ Q.support
  left : (border P).eval 0 ≠ 0
  p : Ridge P (r*4-2)
  q : Ridge Q (s*4-1)

theorem Pair.frame (h : Pair k r s P Q α p q J) (hp : Bound ordinary P (↑(r*4:ℕ)))
    (hq : Bound ordinary Q (↑(s*4:ℕ))) :
    Frame k r s (turn (↑(r*4:ℕ)) P) (turn (↑(s*4:ℕ)) Q) (-J) := by
  obtain ⟨h₁,h₂⟩ := reverse_corner h.first h.pn h.an
  have h₃ := (reverse_corner h.second h.qn h.an).1
  have hr := h.family.left
  refine ⟨h.family,neg_ne_zero.mpr h.jn,turn_source hp hq h.equation (by omega),
    reverse_bound h.family.right hp h.lowP,reverse_bound h.family.right hq h.lowQ,?_,?_,?_,
    first_ridge h.family hp h.lowP,second_ridge h.family hq h.lowQ⟩
  · simpa using h₁
  · simpa using h₃
  · simpa using h₂

end J2.Direct
