module

public import J2.TwoHundred.Seven.Reverse
public import J2.GD.Flux.Transport

/-! # Row divisibility in the inverse chart, including all repeated roots -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J a z : K}
  {f g : Polynomial K} {d E k i : ℕ}

theorem Bound.row_order
    (h : Bound (inward d k) (center z P) (-((d:ℤ)*(E*k:ℕ)))) (hd : 0 < d)
    (hn : coeffX P (d*i) ≠ 0) : (E-i)*k ≤ (coeffX P (d*i)).rootMultiplicity z := by
  let u := coeffX (center z P) (d*i)
  have hu : u ≠ 0 := by
    rw [show u = _ from coeffX_center P z (d*i)]
    exact comp_X_add_C_ne_zero_iff.mpr hn
  have ht : (coeffX P (d*i)).rootMultiplicity z = u.natTrailingDegree := by
    rw [rootMultiplicity_eq_natTrailingDegree,← coeffX_center]
  have hx := coeff_natTrailingDegree_ne_zero.mpr hu
  change (coeffX _ _).coeff _ ≠ 0 at hx
  rw [coeffX_coeff] at hx
  have hh := h _ (MvPolynomial.mem_support_iff.mpr hx)
  rw [wt_inward,idx_left,idx_right,neg_le_neg_iff] at hh
  have hl : d*(E*k) ≤ k*(d*i)+d*u.natTrailingDegree := by exact_mod_cast hh
  rw [mul_left_comm k,← mul_add,mul_comm k] at hl
  have := Nat.le_of_mul_le_mul_left hl hd
  rw [ht,Nat.sub_mul]
  omega

/-- The conditions at the distinct geometric points include their multiplicity
in the base polynomial, so the quotient needs no separability hypothesis. -/
theorem row_divisibility [IsAlgClosed K] (hg : g ≠ 0) (hd : 0 < d)
    (h : ∀ z : K, 0 < g.rootMultiplicity z →
      Bound (inward d (g.rootMultiplicity z)) (center z P)
        (-((d:ℤ)*(E*g.rootMultiplicity z:ℕ)))) (i : ℕ) :
    g^(E-i) ∣ coeffX P (d*i) := by
  by_cases hn : coeffX P (d*i) = 0
  · exact hn.symm ▸ dvd_zero _
  apply GD.dvd_of_orders (pow_ne_zero _ hg)
  intro z
  rw [order_pow hg]
  by_cases hz : 0 < g.rootMultiplicity z
  · exact (h z hz).row_order hd hn
  simp [Nat.eq_zero_of_not_pos hz]

namespace TwoHundred.Seven

abbrev reverse (m : ℕ) (P : Plane K) := reindex (dir 1 1) m 1 P

namespace Sheet

variable [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J)
include h

theorem at_left (hz : 0 < g.rootMultiplicity z) :
    Bound (inward 2 (g.rootMultiplicity z)) (center z (reverse 45 P))
      (-(2*↑(15*g.rootMultiplicity z:ℕ))) := by
  apply Arc.cyclic (E := 15) (F := 20) (n := 32) (M := 45) (d := 2) (k := g.rootMultiplicity z)
    h.tall (layer_border h.second (pow_ne_zero 4 h.monic.ne_zero) _) h.equation h.jn
    (by decide) h.hp h.parityP (by decide) rfl _ _ hz
  · intro i hi hj
    omega
  · change (faceCol (dir 1 1) 45 P).rootMultiplicity z = _
    rw [h.faceP,order_pow h.gm.ne_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem tall_right : Tall Q 20 3 (f^4) := by
  have hn := pow_ne_zero 4 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.second hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.origin]; decide
  · rw [order_pow h.monic.ne_zero,h.origin,natDegree_pow,h.degree]; decide
  · rw [natDegree_pow,h.degree]; decide

theorem at_right (hz : 0 < g.rootMultiplicity z) :
    Bound (inward 2 (g.rootMultiplicity z)) (center z (reverse 60 Q))
      (-(2*↑(20*g.rootMultiplicity z:ℕ))) := by
  have hj : localJac 20 15 Q P = MvPolynomial.C (-J)*x K^32 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg h.equation
  apply Arc.cyclic (E := 20) (F := 15) (M := 60) (d := 2) (k := g.rootMultiplicity z)
    h.tall_right (layer_border h.first (pow_ne_zero 3 h.monic.ne_zero) _) hj
    (neg_ne_zero.mpr h.jn) (by decide) h.hq h.parityQ (by decide) rfl _ _ hz
  · intro i hi hj
    omega
  · change (faceCol (dir 1 1) 60 Q).rootMultiplicity z = _
    rw [h.faceQ,order_pow h.gm.ne_zero]

theorem left_dvd (i : ℕ) : g^(15-i) ∣ coeffX (reverse 45 P) (2*i) :=
  row_divisibility h.gm.ne_zero (by decide : 0 < 2) (fun _ => h.at_left) i

theorem right_dvd (i : ℕ) : g^(20-i) ∣ coeffX (reverse 60 Q) (2*i) :=
  row_divisibility h.gm.ne_zero (by decide : 0 < 2) (fun _ => h.at_right) i

end Sheet
end TwoHundred.Seven
end J2
