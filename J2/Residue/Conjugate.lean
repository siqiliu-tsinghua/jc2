module

public import J2.Residue.Paired
public import J2.Residue.Two

/-! # Transporting a vanishing residue to one conjugate point -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
    {z : K} {m N i : ℕ}

/-- An odd coefficient of an invariant pair vanishes on each half as
soon as it vanishes on the whole pair. -/
theorem AtIndex.conjugate (h : AtIndex P Q (m+m) N i 0) (hm : 0 < m)
    (hd : (border P).natDegree = m+m) (hp : mirror P = P) (hq : mirror Q = Q)
    (hz : z ≠ 0) (ho : (border P).rootMultiplicity z = m)
    (hn : Even N) (hi : i < N) (ht : Odd i) :
    Value (center z P) (center z Q) m N i 0 := by
  obtain ⟨_,_,hw,he⟩ := h
  obtain ⟨B,R,hR,hB,hv⟩ := hw.mirror_split hm hd hp hq hz ho hn hi ht he
  exact ⟨_,_,hR.shift z,by rw [border_center,hB,pow_comp,sub_comp,X_comp,C_comp,
    add_sub_cancel_right],(shift_entry hR.low hm z i).trans hv⟩

end J2.Residue
