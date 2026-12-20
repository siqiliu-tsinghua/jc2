module

public import J2.ThreeNinetyOne.Eleven.Input
public import J2.ThreeNinetyOne.Eleven.Nonzero
public import J2.TwoTwentyEight.SevenVariation
import J2.GD.Jet.Truncate

/-! # The terminal pair and the truncated fourth root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {z β J δ a : K} {l n : ℕ} {w : Weight}

structure Site (P Q : Plane K) (f g s : K[X]) (β J : K) : Prop where
  p : Bound (inward 1 2) P (-44)
  q : Bound (inward 1 2) Q (-55)
  equation : localJac 24 30 P Q = MvPolynomial.C J*x K^49
  jn : J ≠ 0
  term : Terminal 4 5 11 2 49 (border (expandAt 44 P)) (border (expandAt 55 Q)) f g β (2*J)
  jet : Jet 1 4 8 f s

theorem Input.site (h : Input P Q R β J) : ∃ f g s, Site P Q f g s β J := by
  have ht := h.data.at_zero (order h.nz) (by decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path : Shifts 4 5 5 11 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have t := h.terminal
  have he := t.endForm ht path h.data.first h.data.second (n := 49)
    (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.data.equation)
    (g := X+C β) (by simp) (d := 1) rfl (by decide) rfl
  have hd : EndForm 4 5 11 2 (border (expandAt 44 P)) (border (expandAt 55 Q)) β (2*J) := by
    simpa [initialCol,expandAt] using he
  obtain ⟨f,g,hh⟩ := hd.compress (q := 49) (mul_ne_zero (by norm_num) h.data.jn)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s,hs,_⟩ := jet_truncate (f := f) 1 (by decide : 0 < 4) (by decide : 0 < 8)
    (by rw [← coeff_zero_eq_eval_zero,hh.small.base])
  exact ⟨f,g,s,t.first,t.second,h.data.equation,h.data.jn,hh,hs⟩

end J2.ThreeNinetyOne.Eleven
