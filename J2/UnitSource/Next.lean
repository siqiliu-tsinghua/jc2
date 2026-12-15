module

public import J2.UnitSource.Terminal
public import J2.CommonRow.First

/-! # Passing the local source to a strict child -/

@[expose] public section
noncomputable section
namespace J2.UnitSource
open Polynomial Residue Cluster CommonRow

variable {K : Type*} [Field K] {P Q U V W H : Plane K} {a b k m l n r s d e D N c : ℕ}
    {z J : K} {E F R S : ℤ}

theorem next [CharZero K] (h : UnitSource (↑(r*D:ℕ)) (↑(s*D:ℕ)) ((r+s)*D-c) P Q)
    (hc : c ≤ (r+s)*D) (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e) :
    ∃ J : K, J ≠ 0 ∧ First
      (localJac (↑(r*d:ℕ)) (↑(s*d:ℕ)) (focus a b (r*k) P) (focus a b (s*k) Q))
      ((r+s)*d-e) (C J) := by
  have he : -((a:ℤ)*↑(r*k:ℕ)) + -((a:ℤ)*↑(s*k:ℕ)) + a +
      b*↑((r+s)*D-c:ℕ) = ↑((r+s)*d-e:ℕ) := by
    have hn := u.diff hc
    rw [inward_zero,inward_one] at hn
    rw [Nat.cast_sub u.bound]
    linear_combination -hn
  obtain ⟨J,W,hJ,hj,hw⟩ := h.reindex t.ap t.bp t.first t.second he
  rw [u.external,u.external] at hj
  exact ⟨J,hJ,C_ne_zero.mpr hJ,W,hj,hw⟩

/-- Before the critical slope the leading bracket vanishes, even when
higher columns of the source depend on the local ordinate. -/
theorem vanish (h : UnitSource (↑(r*D:ℕ)) (↑(s*D:ℕ)) ((r+s)*D-c) P Q)
    (hc : c ≤ (r+s)*D) (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e)
    (he : e < (r+s)*d) :
    localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (front P (r*k) a b) (front Q (s*k) a b) = 0 := by
  have hb : Bound (inward a b) (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q)
      (↑((r+s)*D-c:ℕ)*inward a b 0) := by
    obtain ⟨W,hw,_⟩ := h
    rw [hw,← add_zero (↑((r+s)*D-c:ℕ)*inward a b 0)]
    exact ((bound_x K _).pow _).mul (nonpos _ _ _)
  unfold front
  rw [← t.first.face_localJac t.second]
  apply hb.face_zero
  rw [u.diff hc]
  omega

end J2.UnitSource
