module

public import J2.Residue.Multiplier
public import J2.Local.Grid

/-! # Recovering the first two translations before a tie of slope at most three -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {α β z : K}
    {D r s c k m N i a b B : ℕ}

namespace Residue

def slide (α β : K) := subst (x K) (y K+C α*x K+x K^2*C β)

theorem Value.slide (h : Value P Q m N i z) (hm : 0 < m) (α β : K) :
    Value (Residue.slide α β P) (Residue.slide α β Q) m N i z := by
  have he (W : Plane K) :
      subst (x K) (shiftY 1 α) (subst (x K) (shiftY 2 β) W) = Residue.slide α β W := by
    simp [subst_subst,shiftY,Residue.slide,mul_comm]
  simpa only [he] using (h.shift hm (by decide : 0 < 2) β).shift hm (by decide : 0 < 1) α

theorem slide_carry (P Q : Plane K) (α β : K) :
    Carry P Q (slide α β P) (slide α β Q) α (C β) := by
  intro G m N i v hm h
  simpa only [slide,map_mul] using h.slide hm α β

end Residue

/-- A tie of slope at most three is preceded only by linear and quadratic
translations. An even grid rules out the linear translation. -/
theorem Shifts.short [CharZero K] (path : Shifts r s c k P Q U V)
    (g : Chart P Q r s D c k) (h : Grid P 0 B 0)
    (t : Tie U V r s k a b) (ht : a ≤ 3*b) :
    ∃ α β, (B = 2 → α = 0) ∧ U = slide α β P ∧ V = slide α β Q := by
  induction path generalizing a b with
  | refl => exact ⟨0,0,fun _ => rfl,by simp [slide],by simp [slide]⟩
  | @push U V H i z path w _ l hz ih =>
    have hi := l.after w hz t
    have h₂ : i < 3 := Nat.lt_of_mul_lt_mul_left (hi.trans_le (ht.trans_eq (mul_comm 3 b)))
    obtain ⟨α,β,he,hU,hV⟩ := ih w (by omega)
    have hh : idx 0 (r*k) ∈ U.support := by
      have he : Starts U (r*k) := by
        constructor <;> rw [path.border_eq.1]
        · exact g.first.ne
        exact g.first.ord
      exact he.mem
    have hd := (path.grid g h).pure l hz g.rp g.kp hh
    have hp := w.ap
    rw [hU,hV]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · refine ⟨z+α,β,fun h => False.elim (by subst B; omega),?_⟩
      have hs (W : Plane K) : subst (x K) (shiftY 1 z) (slide α β W) = slide (z+α) β W := by
        rw [slide,subst_subst,slide,subst_x,map_add,map_add,subst_y,map_mul,subst_C,
          subst_x,map_mul,map_pow,subst_x,subst_C,shiftY,pow_one,map_add]
        congr 2
        ring
      exact ⟨hs _,hs _⟩
    refine ⟨α,z+β,he,?_⟩
    have hs (W : Plane K) : subst (x K) (shiftY 2 z) (slide α β W) = slide α (z+β) W := by
      rw [slide,subst_subst,slide,subst_x,map_add,map_add,subst_y,map_mul,subst_C,
        subst_x,map_mul,map_pow,subst_x,subst_C,shiftY,map_add]
      congr 2
      ring
    exact ⟨hs _,hs _⟩

end J2
