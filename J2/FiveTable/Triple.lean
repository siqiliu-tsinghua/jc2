module

public import J2.FiveTable.Corner
public import J2.FiveTable.Companion
public import J2.Fold.Source

/-! # Three folded equations, including the two nonconstant sources -/

@[expose] public section
noncomputable section
namespace J2.FiveTable
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K}
    {J b z : K} {i j k m n : ℕ}

def companion (W : Plane K) := Fold.drop (read 96 W) 6

def square (F : Series K) : Series K := Fold.row F F (coeffs (fun _ _ _ _ => 1))

structure Triple (F G D : Series K) (J : K) : Prop where
  fg : ∀ k m, Fold.row F G (coeffs (jacWeight 8 12)) k m =
    if k = 17 ∧ m = 6 then J else 0
  fd : ∀ k m, Fold.row F D (coeffs (jacWeight 8 18)) k m =
    if 11 ≤ k then 2*G (k-11) m else 0
  gd : ∀ k m, Fold.row G D (coeffs (jacWeight 12 18)) k m =
    if 11 ≤ k then 3*square F (k-11) m else 0

theorem atom : At 80 17 6 96 1 := by constructor <;> decide

namespace Companion

variable (h : Companion P Q W b J)
include h

theorem raw (k m : ℕ) :
    Fold.row (read 32 P) (read 96 W) (coeffs (jacWeight 8 24)) k m =
      if 17 ≤ k ∧ 6 ≤ m then 2*read 48 Q (k-17) (m-6) else 0 := by
  rw [read_jac (r := 8) (s := 24) h.low h.lowW,
    show localJac (5*(8:ℕ)) (5*(24:ℕ)) P W = 2*x K^96*Q from h.leftW,
    show y K*(2*x K^96*Q) = C (2:K)*(x K^96*y K^1)*Q by rw [map_ofNat]; ring]
  simpa only [map_ofNat] using read_pad (k := k) (m := m) h.high atom (2:K)

theorem raw' (k m : ℕ) :
    Fold.row (read 48 Q) (read 96 W) (coeffs (jacWeight 12 24)) k m =
      if 17 ≤ k ∧ 6 ≤ m then 3*square (read 32 P) (k-17) (m-6) else 0 := by
  rw [read_jac (r := 12) (s := 24) h.high h.lowW,
    show localJac (5*(12:ℕ)) (5*(24:ℕ)) Q W = 3*x K^96*P^2 from h.rightW,
    show y K*(3*x K^96*P^2) = C (3:K)*(x K^96*y K^1)*(P*P) by rw [map_ofNat]; ring]
  have hl : Lower (32+32) (P*P) := h.low.mul h.low
  simpa only [map_ofNat,read_product h.low h.low,square] using
    read_pad (k := k) (m := m) hl atom (3:K)

theorem triple [CharZero K] (hl : read 32 P 6 0 ≠ 0) :
    Triple (read 32 P) (read 48 Q) (companion W) J := by
  have hv : read 32 P 0 0 ≠ 0 := by
    rw [(show At 32 0 0 0 32 by constructor <;> decide).read_eq,TwoTwentyFive.Full.base h.p]
    exact pow_ne_zero _ h.bn
  have hw := corner (G := read 96 W) hv hl
    (fun i hi => by by_contra hh; have ht := of_read hh; unfold At at ht; omega)
    (fun i _ hi => off (v := 24) h.cap hi) h.zero h.fourth
    (fun i j ht => by rw [h.raw,ite_eq_right (by omega)])
  constructor
  · intro k m
    rw [read_jac (r := 8) (s := 12) h.low h.high,
      show localJac (5*(8:ℕ)) (5*(12:ℕ)) P Q = C J*x K^96 from h.jac,
      show y K*(C J*x K^96) = C J*(x K^96*y K^1) by ring]
    exact read_atom atom J
  · intro k m
    rw [companion,← drop_row (s := 18) _ hw,h.raw,show k+6-17 = k-11 by omega,
      Nat.add_sub_cancel,if_congr (show (17 ≤ k+6 ∧ 6 ≤ m+6) ↔ 11 ≤ k by omega) rfl rfl]
  intro k m
  rw [companion,← drop_row (s := 18) _ hw,h.raw',show k+6-17 = k-11 by omega,
    Nat.add_sub_cancel,if_congr (show (17 ≤ k+6 ∧ 6 ≤ m+6) ↔ 11 ≤ k by omega) rfl rfl]

end Companion

end J2.FiveTable
