module

public import J2.Sixfold392.Border

/-! # A common cubic translation at the other root -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def bend (b c d : K) := subst (x K) (y K+C b*x K+C c*x K^2+C d*x K^3)

def stem (a b c d : K) (P : Plane K) := bend b c d (center a P)

theorem stem_zero : stem a 0 0 0 P = center a P := by simp [stem,bend]

private theorem roll (hi : 0 < i) (z b c d : K) :
    ∃ b' c' d' : K, ∀ R : Plane K, ∀ e : ℕ,
    Bound (inward 19 6) (bend b c d (subst (x K) (shiftY i z) R)) (-((19:ℤ)*e)) →
    Bound (inward 19 6) (bend b' c' d' R) (-((19:ℤ)*e)) := by
  by_cases h : i ≤ 3
  · interval_cases i
    · refine ⟨b+z,c,d,?_⟩
      simp only [bend,subst_subst,shiftY,map_add,map_mul,subst_C,subst_x,subst_y,pow_one]
      ring_nf
      exact fun _ _ h => h
    · refine ⟨b,c+z,d,?_⟩
      simp only [bend,subst_subst,shiftY,map_add,map_mul,map_pow,subst_C,subst_x,subst_y]
      ring_nf
      exact fun _ _ h => h
    · refine ⟨b,c,d+z,?_⟩
      simp only [bend,subst_subst,shiftY,map_add,map_mul,map_pow,subst_C,subst_x,subst_y]
      ring_nf
      exact fun _ _ h => h
  refine ⟨b,c,d,?_⟩
  intro R e hr
  have ht := hr.subst (bound_x K (inward 19 6))
    (bound_shiftY (n := i) (by change (i:ℤ)*(-6) ≤ -19; omega) (-z))
  simp [bend,shiftY,subst_subst] at ht
  unfold bend
  ring_nf at ht ⊢
  exact ht

theorem cubic (path : Shifts 6 7 19 1 P Q U V) (h : Reached U V 6 7 19 6) :
    ∃ b c d : K, Reached (bend b c d P) (bend b c d Q) 6 7 19 6 := by
  suffices ∀ b c d : K, Reached (bend b c d U) (bend b c d V) 6 7 19 6 →
      ∃ b c d : K, Reached (bend b c d P) (bend b c d Q) 6 7 19 6 from
    this 0 0 0 (by simpa [bend] using h)
  clear h
  induction path with
  | refl => exact fun b c d h => ⟨b,c,d,h⟩
  | @push U V H i z path t _ _ _ ih =>
    intro b c d h
    obtain ⟨b',c',d',he⟩ := roll t.ap z b c d
    exact ih b' c' d' ⟨he _ _ h.1,he _ _ h.2⟩

theorem Table.reach [CharZero K] [IsAlgClosed K] (h : Table P Q d)
    (hp : Starts (center a P) 6) (hq : Starts (center a Q) 7) :
    ∃ b c w : K, Reached (stem a b c w P) (stem a b c w Q) 6 7 19 6 := by
  have ht : Perturbed (center a P) (center a Q) 6 7 4 38 := by
    refine ⟨by decide,by decide,by decide,hp,hq,?_⟩
    change x K^38 ∣ localJac 24 28 (subst _ _ _) (subst _ _ _)
    rw [localJac_subst_y,show pderiv 1 (y K+C a) = 1 by simp [y],mul_one]
    simpa only [center,map_pow,subst_x] using map_dvd (center a) h.div
  obtain ⟨U,V,path,_,he⟩ := ht.reach (by decide : 0 < 19) (by decide : 0 < 6)
    (by decide) (by decide)
  exact cubic path he


end J2.Sixfold392
