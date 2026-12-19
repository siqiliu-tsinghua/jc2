module

public import J2.ThreeEightyNine.EightDiagonal

/-! # Nonvanishing and degree of the normalized moment polynomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

namespace Three

theorem start (g : Three P Q R T f J p n) (j : ℕ) :
    At 3 (forward T 66 j) (entry (T j) 3 65) := by
  obtain ⟨v,hv⟩ := Octuple.signals g.toBoard.toFace
  have hs : At 3 (forward T 66 j) _ := Octuple.leading_sum g.toBoard.toFace
    g.base g.low (v:=v) (fun i hi => (hv i hi).2.1) g.rows j
  have he : entry (T j) 3 65 = _ := (slice_coeff ..).symm.trans hs.coeff
  rw [he]
  exact hs

theorem seed (g : Three P Q R T f J p n) : entry (T 2) 3 65 ≠ 0 := by
  intro he
  let v (j : ℕ) := entry (T j) 3 65
  have h₀ : v 0 = 0 := by
    by_contra hn
    have := g.support (r:=0) hn
    omega
  have h₁ : v 1 = 0 := by
    by_contra hn
    have := g.support (r:=0) hn
    omega
  have hd := At.det (r := fun _ : Fin 3 => 3) (s := fun _ => 0)
    (A := principal (forward T 66) 3) (G := Matrix.of fun r s : Fin 3 => v (r.val+s.val))
    fun r s => g.start (r.val+s.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero]
    at hd
  apply g.lead
  rw [hd.coeff,Matrix.det_fin_three]
  change v 2 = 0 at he
  norm_num [h₀,h₁,he]

theorem diagonal (g : Three P Q R T f J p n) :
    ∃ A ≠ (0:K), ∀ r : ℕ,
      entry (T (p*r+2)) (3+r) 65 = A^r * entry (T 2) 3 65 := by
  obtain ⟨A,hA,h⟩ := g.geometric
  refine ⟨A,hA,?_⟩
  intro r
  induction r with
  | zero => simp
  | succ r ih => rw [h,ih,pow_succ',mul_assoc]

theorem moment_degree (g : Three P Q R T f J p n) (r : ℕ) :
    (forward T 66 (p*r+2)).natDegree = 3+r := by
  obtain ⟨A,hA,h⟩ := g.diagonal
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i)
    rw [forward,slice_coeff]
    by_contra hn
    have := g.support hn
    have := Nat.mul_lt_mul_of_pos_left (by omega : r < u) g.split.pos
    omega
  · apply le_natDegree_of_ne_zero
    rw [forward,slice_coeff,show 66-1 = 65 by decide,h]
    exact mul_ne_zero (pow_ne_zero _ hA) g.seed

end Three

end J2.ThreeEightyNine.Eights
