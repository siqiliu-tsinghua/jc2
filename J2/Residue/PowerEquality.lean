module

public import J2.Residue.Equality

/-!
# Equality for the residues of arbitrary powers

Reversal is multiplicative for polynomials below a common weight bound.
We keep a table for the original pair to transport its source equation,
and one for the power to read the distinguished residue.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q R W : Plane K} {l k m n γ i d p : ℕ}

theorem Bound.reindex_pow {w : Weight} {a : ℤ} (hp : Bound w P a) (j : Fin 2) (p : ℕ) :
    reindex w (p*a) j (P^p) = reindex w a j P ^ p := by
  induction p with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    simpa using reindex_C w 0 j (1:K)
  | succ p ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,(hp.pow p).reindex_mul hp,ih]

namespace Residue

theorem Table.invert_power (h : Table P Q R m n γ) (p : ℕ) :
    invert γ (n*p) (Q^p) = (invert γ n Q)^p := by
  unfold invert
  rw [Nat.cast_mul,mul_comm (n:ℤ),mul_assoc,h.second.reindex_pow]

variable [CharZero K] [IsAlgClosed K] {E F G H : ℕ} {c : ℤ}

theorem Table.power_lower (t : Table P Q W m n γ) (h : Table P (Q^p) R m (n*p) γ)
    (hm : 0 < m) (hj : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hE : E+G = m*γ) (hF : F+H = n*γ) (hg : (γ-c)*m ≤ G)
    (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = (n*p)*γ)
    (he : ((G:ℤ)+d-↑(H*p:ℕ))*m = G) (hl : E = m*l)
    (A : Plane K → Plane K → Prop) (base : A P Q)
    (step : ∀ {U V : Plane K} {a : ℕ} (z : K), l < a → a ≤ γ → A U V →
      A (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V))
    (hk : l ≤ k) (hk' : k ≤ γ) (hp : Level (dir 1 k) P m) :
    ∃ U V, A U V ∧ Level (dir 1 l) U m := by
  induction k,hk using Nat.le_induction generalizing P Q R W with
  | base => exact ⟨P,Q,base,hp⟩
  | succ k hk ih =>
    have ht : (γ-(k+1))*m < G := by
      rw [Nat.sub_mul,mul_comm γ,mul_comm (k+1)]
      have hle := Nat.mul_le_mul_left m hk'
      have := Nat.mul_lt_mul_of_pos_left (show l < k+1 by omega) hm
      omega
    have hj' := (t.source hj hc hE hF).power p
    rw [← t.invert_power] at hj'
    obtain ⟨z,hz⟩ := h.power_step hm hj' hg hr hd he hk' ht hp
    have hh := h.shear hk' z
    rw [map_pow] at hh
    exact ih (t.shear hk' z) hh (hj.shear (k+1) z)
      ((Low.shear_entry h.low hm _ _ _).trans_ne hr) (step z (by omega) hk' base) (by omega) hz

end Residue
end J2
