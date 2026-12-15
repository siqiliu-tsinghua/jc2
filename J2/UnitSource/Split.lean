module

public import J2.UnitSource.Next
public import J2.Cluster.Normalized

/-! # The two leading powers at a strict cut -/

@[expose] public section
noncomputable section
namespace J2.UnitSource
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V W H : Plane K} {a b k m l n r s d e D N c : ℕ}
    {z J : K} {E F R S : ℤ}

variable [CharZero K]

theorem split (h : UnitSource (↑(r*D:ℕ)) (↑(s*D:ℕ)) ((r+s)*D-c) P Q)
    (hr : 0 < r) (hs : 0 < s) (hco : r.Coprime s) (hk : 0 < k) (hc : c ≤ (r+s)*D)
    (h₁ : Starts P (r*k)) (h₂ : Starts Q (s*k)) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d) :
    ∃ H : Plane K, Split P Q H r s k a b := by
  have hp := h₁.top t.first
  have hq := h₂.top t.second
  have hj := u.ordinary_commute (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    (h.vanish hc t u hlt)
  have hn : 0 < (a:ℤ)*k := by exact_mod_cast Nat.mul_pos t.ap hk
  have hf (F : Plane K) (n : ℕ) : IsWeightedHomogeneous (-(inward a b)) (front F (n*k) a b)
      (n*((a:ℤ)*k)) := by
    have hh := homogeneous_neg_iff.mpr
      (homogeneous_face (inward a b) (-((a:ℤ)*(n*k : ℕ))) F)
    rw [neg_neg,Nat.cast_mul,mul_left_comm] at hh
    unfold front
    rw [Nat.cast_mul,mul_left_comm (a:ℤ)]
    exact hh
  obtain ⟨H,α,β,hnH,hw,hα,hβ,hP,hQ⟩ :=
    commonPower_of_jac_zero hn hr hs hco hp.ne hq.ne (hf P r) (hf Q s) hj
  change front P (r*k) a b = C α * H^r at hP
  change front Q (s*k) a b = C β * H^s at hQ
  have hh : IsWeightedHomogeneous (inward a b) H (-((a:ℤ)*k)) := by
    simpa only [neg_neg] using homogeneous_neg_iff.mpr hw
  obtain ⟨y,hy⟩ := top_exists (axis 1) hnH
  have htop := h₁.front_height t.ap b
  rw [hP,Nat.cast_mul] at htop
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r:ℤ) ≠ 0)
    (((hy.pow r).C_mul hα).unique htop)
  subst y
  refine ⟨H,hnH,hh,?_,hy,α,β,hα,hβ,hP,hQ⟩
  by_contra hnot
  obtain ⟨i,j,hm⟩ := (not_wide_iff hnH).mp hnot
  rcases t.wide with hwide | hwide
  · rw [hP] at hwide
    exact hwide.not_mono ((hm.pow _).C_mul hα)
  · rw [hQ] at hwide
    exact hwide.not_mono ((hm.pow _).C_mul hβ)

end J2.UnitSource
