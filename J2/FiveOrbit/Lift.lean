module

public import J2.FiveOrbit.Stage
public import J2.FiveOrbit.Weight
public import J2.OneFifty.Endgame

/-! # Light-center bounds and weighted border factors for the two cubic roots -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}
variable {k r s : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem weighted_border (hp : border P = f^3) (k j : ℕ) :
    border (y K^(3*k)*P^j) = (X^k*f^j)^3 := by
  rw [map_mul,map_pow,border_y,map_pow,hp,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    mul_comm k,mul_comm j]

namespace Input
variable (h : Input P Q H f L J a b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem start (k j : ℕ) : Starts (y K^(3*k)*P^j) (3*(k+j*8)) := by
  rw [mul_add,mul_left_comm 3 j]
  exact (h.toFace.at_zero h.root (by decide)).first.ypow_mul _ _

omit [CharZero K] [IsAlgClosed K] in
theorem weight (k j : ℕ) : Bound (inward ↑(7:ℕ) ↑(5:ℕ)) (y K^(3*k)*P^j)
    (-((↑(7:ℕ):ℤ)*↑(3*(k+j*8):ℕ))) := by
  rw [mul_add,mul_left_comm 3 j]
  exact h.tie.first.ypow_mul _ _

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (k j : ℕ) :
    focus 7 5 (3*(k+j*8)) (y K^(3*k)*P^j) = y K^(3*k)*(inner P)^j := by
  rw [mul_add,mul_left_comm 3 j]
  exact h.tie.first.focus_ypow_mul _ _

theorem light (hz : z ≠ 0) (ho : f.rootMultiplicity z = 2)
    (hr : PowerRow 3 (y K^k*P^j) i g) (hj : 0 < j) (hi : i < 6*(2*j+1)) :
    4*j ≤ g.rootMultiplicity z := by
  have hp : Starts (center z P) (3*2) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,ho])
  have hq : Starts (center z Q) 8 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.second,order_pow h.monic.ne_zero,ho])
  have hw : (border (y K^k)).eval z ≠ 0 := by simp [hz]
  have he : localJac 48 36 (center z Q) (center z P) = MvPolynomial.C (-J)*x K^79 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg (h.toFace.centered z)
  have ht := hr.order_partner_power (a := 6) (c := 5) (E := 48) (F := 36)
    hj (by decide) (by decide) hw hp hq he (neg_ne_zero.mpr h.jn) rfl rfl
    (by decide) (by decide) (by decide +kernel)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem factor (hg : g ≠ 0) (h₀ : 2*(k+j*8) ≤ g.rootMultiplicity 0)
    (h₁ : 4*j ≤ g.rootMultiplicity a) (h₂ : 4*j ≤ g.rootMultiplicity b) :
    (X^k*f^j)^2 ∣ g := by
  have hf := three_exact h.monic h.degree h.left_ne h.right_ne h.sep h.root h.one h.two
  simp only [hf,mul_pow,← pow_mul,← mul_assoc]
  rw [← pow_add]
  exact three_dvd hg h.left_ne h.right_ne h.sep (by omega) (by omega) (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem border_child {L' : K[X]} (hs : Stage (inner P) (outer Q) L' v) (k j : ℕ) :
    border (focus 7 5 (3*(k+j*8)) (y K^(3*k)*P^j)) = (X^k*L'^j)^3 := by
  rw [h.weighted]
  exact weighted_border hs.first k j

theorem lift {L' : K[X]} (hs : Stage (inner P) (outer Q) L' v) (hj : 0 < j)
    (hl : l ≤ 6*(2*j+1))
    (arith : ∀ i z : ℕ, 7*(3*(k+j*8)) < 5*i+7*z →
      i+z+4*j+4*j ≤ 3*(k+j*12) → 2*(k+j*8) ≤ z) :
    ∃ S, x K^l ∣ y K^(3*k)*P^j-S^3 := by
  have hd (D : K[X]) (hd : D ≠ 0) : (X^k*D^j).natDegree = k+j*D.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hd),natDegree_X_pow,natDegree_pow]
  have hw : Level (dir 1 1) (y K^(3*k)*P^j) (3*(k+j*12)) := by
    apply (((bound_y _ _).pow _).mul (h.level.pow _)).mono
    rw [dir_one]
    push_cast
    exact le_of_eq (by ring)
  have hz := (hd f h.monic.ne_zero).trans (by rw [h.degree])
  have ht := (hd L' hs.ne).trans (by rw [hs.degree])
  suffices ∃ S, border S = X^k*f^j ∧ Level (dir 1 1) S (k+j*12) ∧
      x K^l ∣ y K^(3*k)*P^j-S^3 by
    obtain ⟨S,_,_,hS⟩ := this
    exact ⟨S,hS⟩
  apply Approx.lift (by decide) ((monic_X_pow k).mul (h.monic.pow j)).ne_zero hz
    (weighted_border h.first k j) hw
  intro i g hi hr hh
  have h₁ := h.light h.left_ne h.one hr hj (hi.trans_le hl)
  have h₂ := h.light h.right_ne h.two hr hj (hi.trans_le hl)
  refine h.factor hr.nz ?_ h₁ h₂
  have h₃ := three_orders hr.nz h.left_ne.symm h.right_ne.symm h.sep
  rw [row_order_zero] at h₃ ⊢
  have hm : 0 < k+j*8 := by omega
  have hs' := h.start k j
  have hb := h.weight k j
  rcases hr.initial_order (by decide) hm hs' hb (by decide) with h₀|h₀
  · exact h₀
  by_contra! he
  obtain ⟨u,M,hM,_,hu⟩ := hr.descend (by decide) hm hs' hb (by decide)
    (by omega) ht (h.border_child hs k j)
  have := hM.pos
  exact he.not_ge (arith i _ (by omega) (by omega))

end Input

end J2.FiveOrbit
