module

public import J2.Residue.Ramify
public import J2.Poles.Angle

/-! # Transporting a gap in the residue expansion through two adjacent sides -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {m n k i j a b N M : ℕ} {v : K}

theorem AtIndex.below (h : AtIndex (ramify b P) (ramify b Q) m (b*N) i v)
    (hb : 0 < b) (hm : 0 < m) (hk : k ≤ N) (hi : i < b*k)
    (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hl : ∀ B R, Piece P Q B R m N → ∀ j, j < k → entry R j (m-1) = 0) :
    v = 0 := by
  have hN : 0 < N := (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hi)).trans_le hk
  obtain ⟨B,R,hw,ht⟩ := prepared hp hd hm hN Q
  obtain ⟨D,S,hs,he⟩ := h
  have hv := hs.border_of_degree (Nat.mul_pos hb hN) hp hd one_ne_zero
    (by rw [border_ramify hb,map_one,one_mul])
  have hx := x_dvd_entry ((hw.ramified hb).unique hs (by rw [hv,border_ramify hb,ht]))
    (hi.trans_le (Nat.mul_le_mul_left _ hk)) (m-1)
  have hr : X^k ∣ slice R (m-1) :=
    X_pow_dvd_iff.mpr fun j hj => by rw [slice_coeff,hl _ _ hw j hj]
  have hd' : X^(b*k) ∣ slice (ramify b R) (m-1) := by
    rw [slice_ramify,pow_mul,← expand_X (R := K),← map_pow]
    exact map_dvd (expand K b) hr
  rw [entry_sub,he,sub_eq_zero,← slice_coeff] at hx
  exact hx.symm.trans (X_pow_dvd_iff.mp hd' i hi)

/-- The contribution of a cluster before the index of the first nonzero
term on a second, possibly ramified, edge. -/
theorem Value.below (h : Value U V m M i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hk : k ≤ N)
    (hu : Bound (inward a 1) U (-((a:ℤ)*m))) (hv : Bound (inward a 1) V (-((a:ℤ)*n)))
    (hu' : reindex (inward a 1) (-((a:ℤ)*m)) 1 U = ramify b P)
    (hv' : reindex (inward a 1) (-((a:ℤ)*n)) 1 V = ramify b Q)
    (hi : i+a*(m-1) < a*n+b*k) (hN : a*m+(a*n+b*N) ≤ M)
    (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hl : ∀ B R, Piece P Q B R m N → ∀ j, j < k → entry R j (m-1) = 0) :
    v = 0 := by
  rcases lt_or_ge (i+a*(m-1)) (a*n) with ht|ht
  · exact h.early hm ha (by decide : 0 < 1) hu hv (by omega) (by omega)
  have hx := h.next hm ha (by decide : 0 < 1) hu hv (j := i+a*(m-1)-a*n)
    (M := b*N) (by omega) (by omega)
  rw [Nat.cast_one,hu',hv'] at hx
  exact hx.below hb hm hk (by omega) hp hd hl

end J2.Residue
