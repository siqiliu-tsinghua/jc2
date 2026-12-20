module

public import J2.NineSixteen.Late

/-! # 由特征一百零七的两组非零坐标排除四百次表第五条 -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem Model.impossible {t : Twelve375.Jet K} (h : Model P Q t) : False := by
  obtain ⟨O,hO,σ,hs,ht,hl⟩ := h.reduce
  obtain ⟨ρ,hr,ha,i,hi,hn⟩ := normalize_face hs ht hl
  exact hn ((init_state hr ha).finish i hi)

end J2.NineSixteen

namespace J2.FourHundred

theorem track5 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (h : Routed P Q H z 9 16 20 5 20 5 5 1 5 4 4 ⟨20,5,[]⟩) : False := by
  obtain ⟨_,_,_,_,hi⟩ := NineSixteen.input h
  obtain ⟨_,_,hm⟩ := hi.model
  exact hm.impossible

end J2.FourHundred
