module

public import J2.TwoForty.Twins.Frame
public import J2.Twin.Double

/-! # Separating a double root by a linear test of weight three -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {P Q U V A B H : Plane K} {f g F S : Polynomial K}
    {α β J z : K} {a b d e r k : ℕ}

theorem linear_three (t : K) : Bound (dir 1 3) (linear t) (↑(1*3:ℕ)) := by
  have hc : Bound (dir 1 3) (1 : Plane K) 0 := by simpa using bound_C (dir 1 3) (1:K)
  exact ((bound_y _ _).add (hc.mono (by decide))).sub (((bound_x _ _).C_mul _).mono (by decide))

theorem linear_unit (F : Polynomial K) (α β : K) :
    border (read 5 1 0 α F (linear β)) = 1 := by
  rw [read,border_test (by decide) (by decide)]
  simp [linear]

variable [CharZero K] [IsAlgClosed K]

theorem Frame.double (h : Frame P Q A B f F α J) (hz : f.rootMultiplicity z = 2) : False := by
  obtain ⟨U,V,g,S,β,u|u|u⟩ := h.away
  · have he : read 5 1 (-1) β S (linear β) =
        x K^2*(x K^3*y K+zoom 5 1 (along S)) := by
      simp [read,test,linear]; ring
    obtain ⟨v,h₁,h₂⟩ := h.compare u (linear_three β) (i := 37) (by decide)
      (m := 0) (L := read 5 1 0 α F (linear β)) (by simp) he
      (j := 7) (l := 5) rfl rfl (by decide) (by decide) (by decide)
    have hv := u.side.before_six u.cap h₂ (by decide)
    exact h.left.side.double h.left.clock h.left.zero hz (hv ▸ h₁) (linear_unit _ _ _)
  · have he : read 9 2 (-1) β S (linear β) =
        x K^4*(x K^5*y K+zoom 9 2 (along S)) := by
      simp [read,test,linear]; ring
    obtain ⟨v,h₁,h₂⟩ := h.compare u (linear_three β) (i := 37) (by decide)
      (m := 0) (L := read 5 1 0 α F (linear β)) (by simp) he
      (j := 7) (l := 16) rfl rfl (by decide) (by decide) (by decide)
    have hv := u.side.half u.cap h₂ (by decide)
    exact h.left.side.double h.left.clock h.left.zero hz (hv ▸ h₁) (linear_unit _ _ _)
  · have he : read 23 4 (-1) β S (linear β) =
        x K^8*(x K^15*y K+zoom 23 4 (along S)) := by
      simp [read,test,linear]; ring
    obtain ⟨v,h₁,h₂⟩ := h.compare u (linear_three β) (i := 37) (by decide)
      (m := 0) (L := read 5 1 0 α F (linear β)) (by simp) he
      (j := 7) (l := 2) rfl rfl (by decide) (by decide) (by decide)
    have hv := u.side.quarter u.cap h₂ (by decide)
    exact h.left.side.double h.left.clock h.left.zero hz (hv ▸ h₁) (linear_unit _ _ _)

theorem second {l : ℕ} (h : Branch P Q H z 80 2 3 20 5 5 1 5 4 2)
    (s : PositiveSide P Q U 2 3 80 70 10 20 5 10 1 l 30 9) : False := by
  obtain ⟨_,_,_,_,hu,hf,hp,hz⟩ := input h s
  obtain ⟨_,_,_,_,h⟩ := prepare hu hf hp
  exact h.double hz

end J2.TwoForty.Twins
