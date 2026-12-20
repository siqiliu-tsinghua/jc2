module

public import J2.ThreeEightyNine.Jet.Normalize
import J2.ThreeEightyNine.Jet.Case193
import J2.ThreeEightyNine.Jet.Case241
import J2.ThreeEightyNine.Jet.Case724

/-! # Exclusion over an arbitrary field of characteristic 1789 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c x y z u v w q t d e r s m : K} {L W : K[X]}

theorem Source.impossible [CharP K 1789] (h : Source a b c x y z u v w L W q) : False := by
  rcases angles _ _ h.packet.choices with hk|hk|hk
  · have hm : (193:K) ≠ 0 := by simpa using (small_ne (K:=K) (n:=193) (by decide) (by decide))
    obtain ⟨_,_,_,_,_,_,g⟩ := h.to_input hm hk
    exact Case193.impossible g
  · have hm : (241:K) ≠ 0 := by simpa using (small_ne (K:=K) (n:=241) (by decide) (by decide))
    obtain ⟨_,_,_,_,_,_,g⟩ := h.to_input hm hk
    exact Case241.impossible g
  have hm : (724:K) ≠ 0 := by simpa using (small_ne (K:=K) (n:=724) (by decide) (by decide))
  obtain ⟨_,_,_,_,_,_,g⟩ := h.to_input hm hk
  exact Case724.impossible g

end J2.ThreeEightyNine.Jet
