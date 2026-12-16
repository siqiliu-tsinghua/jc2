module

public import J2.FiveTable.Frame

/-! # Removing three resonant coefficients of the difference of powers -/

@[expose] public section
noncomputable section
namespace J2.FiveTable
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K}
    {J b z : K} {i j k m n : ℕ}

def defect (P Q : Plane K) := Q^2-P^3

structure Ready (P Q : Plane K) (b J : K) : Prop extends Frame P Q b J where
  fourth : entry (defect P Q) 20 80 = 0
  eighth : entry (defect P Q) 40 64 = 0
  twelfth : entry (defect P Q) 60 48 = 0

private theorem at_slot (hn : 0 < n) (hj : entry P 0 j = b) (Q R : Plane K) (u : K) :
    entry (Q-C u*(x K^n*P)+x K^(2*n)*R) n j = entry Q n j-u*b := by
  rw [entry_add,entry_x_pow_mul (by omega : n < 2*n),add_zero,entry_sub,entry_scale]
  simpa [hj] using congrArg (fun t => entry Q n j-u*t) (entry_pad P 0 j n)

private theorem below (hi : i < n) (P Q R : Plane K) (u : K) (j : ℕ) :
    entry (Q-C u*(x K^n*P)+x K^(2*n)*R) i j = entry Q i j := by
  rw [entry_add,entry_x_pow_mul (by omega : i < 2*n),add_zero,entry_sub,entry_scale,
    entry_x_pow_mul hi,mul_zero,sub_zero]

private theorem first (P Q : Plane K) (u : K) :
    defect P (Q-C u*(x K^20*P)) =
      defect P Q-C (2*u)*(x K^20*(P*Q))+x K^(2*20)*(C u^2*P^2) := by
  rw [map_mul,map_ofNat,defect,defect]
  ring

private theorem second (P Q : Plane K) (u : K) :
    defect (P-C u*x K^40) Q =
      defect P Q-C (-3*u)*(x K^40*P^2)+x K^(2*40)*(C u^3*x K^40-3*C u^2*P) := by
  rw [map_mul,map_neg,map_ofNat,defect,defect]
  ring

private theorem third (P Q : Plane K) (u : K) :
    defect P (Q-C u*x K^60) =
      defect P Q-C (2*u)*(x K^60*Q)+x K^(2*60)*C u^2 := by
  rw [map_mul,map_ofNat,defect,defect]
  ring

variable [CharZero K]

theorem Frame.normalize (h : Frame P Q b J) :
    ∃ u V, Ready (P-C u*x K^40) V b J := by
  have hp : entry (P*Q) 0 80 = b^20 := by
    apply TwoTwentyFive.Full.base
    rw [map_mul,h.p,h.q,mul_mul_mul_comm,← pow_add,← pow_add]
  let a := entry (defect P Q) 20 80/(2*b^20)
  let T := Q-C a*(x K^20*P)
  have ha : entry (defect P T) 20 80 = 0 := by
    unfold T
    rw [first,at_slot (by decide : 0 < 20) hp]
    unfold a
    field_simp [h.bn]
    ring
  have hq : entry (P^2) 0 64 = b^16 := by
    apply TwoTwentyFive.Full.base
    rw [map_pow,h.p,mul_pow,← pow_mul,← pow_mul]
  let u := entry (defect P T) 40 64/(-3*b^16)
  let U := P-C u*x K^40
  have hu : entry (defect U T) 40 64 = 0 := by
    unfold U
    rw [second,at_slot (by decide : 0 < 40) hq]
    unfold u
    field_simp [h.bn]
    ring
  have ht : Frame U T b J := (h.linear a).shiftP u
  let c := entry (defect U T) 60 48/(2*b^12)
  refine ⟨u,_,ht.shiftQ c,?_,?_,?_⟩
  · rw [third,below (by decide : 20 < 60),second,below (by decide : 20 < 40),ha]
  · rw [third,below (by decide : 40 < 60)]
    exact hu
  rw [third,at_slot (by decide : 0 < 60) (TwoTwentyFive.Full.base ht.q)]
  change entry (defect U T) 60 48-2*c*b^12 = 0
  unfold c
  field_simp [h.bn]
  ring

end J2.FiveTable
