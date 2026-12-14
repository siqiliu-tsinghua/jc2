module

public import J2.ShortNine.Input
public import J2.TwoTwenty.Verify.Coordinates

/-! # Three short polynomial tests for the square root -/

@[expose] public section
noncomputable section
namespace J2.ShortNine
open Polynomial TwoTwenty TwoTwenty.Verify Check.Packed

variable {E : Type*} [Field E] [CharP E 31] {k : Polynomial E} {a b t : E} {m n : ℕ}

theorem normalize (hw : Feasible k) (ha : a ≠ 0)
    (hf : GD.Agree 31 (k^2) (Good.linear a^m*Good.linear b^n)) :
    Feasible (family (m*16%31) (n*16%31) (b/a)) := by
  obtain ⟨p,hp,hz,hs⟩ := hw
  have hh := Good.agree_stretch hf a⁻¹
  change GD.Agree 31 (Good.dilate a⁻¹ (k^2))
    (Good.dilate a⁻¹ (Good.linear a^m*Good.linear b^n)) at hh
  rw [map_pow,map_mul,map_pow,map_pow,dilate_linear,dilate_linear,mul_inv_cancel₀ ha,
    ← div_eq_mul_inv] at hh
  have hk : (Good.dilate a⁻¹ k).coeff 0 = 1 := by simp [Good.coeff_dilate,hs.unit]
  have h₁ := (hh.pow 16).trans (family_power m n 16 (b/a))
  rw [← pow_mul] at h₁
  have h₂ := (mod31 hk (2*16)).symm.trans h₁
  rw [show 2*16%31 = 1 by rfl,pow_one] at h₂
  refine ⟨_,hp.turn (inv_ne_zero ha),by simp [Coords.turn,hz],
    (hs.turn (inv_ne_zero ha)).congr ?_ (by simp [weights])⟩
  intro i hi
  rw [← h₂.coeff (by omega : i < 31),Good.coeff_dilate,weights]

/-- Two quadrics and the first six linear equations suffice. -/
def rows (m n : ℕ) := equations (Verify.coeff m n) (fun _ => scalar (lit 0)) 4

theorem exclude (hw : Feasible (family m n t)) {j : ℕ} {c : Proof}
    (hc : clears (rows m n) j (lit 1) [7,11,13,17] c = true) : False := by
  obtain ⟨p,hp,hz,hs⟩ := hw
  let z : ℕ → E := fun _ => 0
  have h₀ (i : ℕ) (hi : 23 ≤ i) (hj : i < 31) :
      Represents (assign p t z) (scalar (lit 0)) (p.l*0) := by
    rw [mul_zero]
    exact Represents.constant (word_zero _)
  have hr : Relations (assign p t z) 2 (rows m n) :=
    (assigned (assigned_coeff p t z _ _) h₀).relations hs (by decide : 4 ≤ 8)
  exact (tail_only hp hs.square hr (word_one t) one_ne_zero hc).1 hz

end J2.ShortNine
