module

public import J2.Split360.Nine.Cubic

/-! # Orders of the two root series after ramification -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
open GD (Agree)


structure Heavy (P Q : Plane K) (b : K) : Prop where
  monic : MonicY P 30
  angle : Angle Q b
  scale : zoom 1 2 P=x K^30*Q

theorem Heavy.entry (h : Heavy P Q b) (m i k : ℕ) :
    (term m 30 Q i).coeff k=
      if 2 ∣ k+i then (term m 30 P i).coeff ((k+i)/2) else 0 := by
  have he := congrArg (fun p : K[X] => p.coeff (k+i))
    (term_zoom h.monic h.angle.monic h.scale m i)
  rw [coeff_expand (by decide : 0<2),coeff_X_pow_mul] at he
  exact he.symm

theorem Heavy.coeff (h : Heavy P Q b) (m i k : ℕ) :
    (term m 30 P i).coeff k=
      if i ≤ k*2 then (term m 30 Q i).coeff (k*2-i) else 0 := by
  rw [← coeff_expand_mul (by decide : 0<2),term_zoom h.monic h.angle.monic h.scale,
    coeff_X_pow_mul']

theorem Heavy.order (h : Heavy P Q b) (m i k : ℕ) (hk : 2*k ≤ i+1) :
    X^k ∣ term m 30 P i := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [h.coeff,ite_eq_right (by omega)]

theorem Heavy.cubic_order [CharZero K] (h : Heavy P Q b)
    (hi : 11 ≤ i) (hn : i < 18) (hk : 2*k ≤ i+3) : X^k ∣ term 3 30 P i := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [h.coeff]
  split
  · rcases h.angle.vanish hi hn with ⟨h₀,h₁⟩
    rcases (by omega : j*2-i=0 ∨ j*2-i=1) with he|he
    · rw [he,h₀]
    · rw [he,h₁]
  rfl

theorem Heavy.base (h : Heavy P Q b) (m j : ℕ) :
    (term m 30 P (2*j)).coeff j=(rowAt m Q 0).coeff (2*j) := by
  rw [h.coeff,ite_eq_left (by omega),show j*2-2*j=0 by omega,rowAt_entry]

theorem Heavy.next (h : Heavy P Q b) (m j : ℕ) :
    (term m 30 P (2*j)).coeff (j+1)=(rowAt m Q 2).coeff (2*j) := by
  rw [h.coeff,ite_eq_left (by omega),show (j+1)*2-2*j=2 by omega,rowAt_entry]

theorem short_jet_eq (h : Agree n f g) (hf : f.natDegree < n) (hg : g.natDegree < n) : f=g := by
  ext j
  rcases lt_or_ge j n with hj|hj
  · exact h.coeff hj
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hj),coeff_eq_zero_of_natDegree_lt (hg.trans_le hj)]

theorem truncate (f : K[X]) (hn : 0<n) : ∃ g : K[X], g.natDegree < n ∧ Agree n g f := by
  have h : (X:K[X])^n ≠ 1 := by
    intro he
    have := congrArg natDegree he
    simp [hn.ne'] at this
  refine ⟨_,?_,dvd_modByMonic_sub f (X^n)⟩
  simpa using natDegree_modByMonic_lt f (monic_X_pow n) h

end J2.Split360.Nine
