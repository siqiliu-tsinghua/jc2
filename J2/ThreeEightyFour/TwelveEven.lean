module

public import J2.ThreeEightyFour.TwelveNoDirection

/-! # Support and parity of the entire chart with four triple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem full_bound {m : ℕ} (h : Level (dir 1 1) P m)
    (hp : zoom 1 1 (center z P) = x K^n*U) (hi : m < n+i) : coeffX U i = 0 := by
  rw [Level,dir_one,mul_one] at h
  have ht : Bound (dir 1 1) (center z P) m :=
    h.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide)))
  have hh : Bound (axis 0) (zoom 1 1 (center z P)) m := by
    rw [zoom,pow_one]
    exact ht.subst (bound_x _ _) ((bound_x _ _).mul (bound_y _ _))
  rw [hp] at hh
  rw [← coeffX_pad U n i]
  exact hh.coeffX_zero (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem Attached.ends (a : Attached P Q) :
    (∀ i, 8 < i → coeffX P i = 0) ∧ (∀ i, 12 < i → coeffX Q i = 0) := by
  obtain ⟨U,V,f,J,z,a,b,g,hp,hq,hz,h₀,t,ha,_,rfl,rfl⟩ := a.parent
  constructor
  · intro i hi
    rw [coeffX_scale,full_bound (U := focus 1 1 24 (center z U)) hp (zoom_eq t.first) (by omega : 32 < 24+i),mul_zero]
  intro i hi
  rw [coeffX_scale,full_bound (U := focus 1 1 36 (center z V)) hq (zoom_eq t.second) (by omega : 48 < 36+i),mul_zero]

theorem Column.even_table (h : Column P Q f J) (a : Attached P Q)
    (hc : (group f 3).card = 4) :
    (∀ i, i%2 = 1 → coeffX P i = 0) ∧ (∀ i, i%2 = 1 → coeffX Q i = 0) := by
  obtain ⟨ho,hg⟩ := h.odd_rows a hc
  obtain ⟨hp,hq⟩ := a.ends
  have he (i : ℕ) (hi : i%2 = 1) : coeffX P i = 0 := by
    rcases lt_or_ge i 9 with hi'|hi'
    · exact ho i hi' hi
    exact hp i hi'
  refine ⟨he,?_⟩
  obtain ⟨F,H,b,c,e,hF,_⟩ := (a.lift h).witness
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hl : 12 < i
    · exact hq i hl
    have hh := tangent h.first h.second h.monic.ne_zero e hF
      (fun j _ => he j) (fun j hj => ih j hj) hi (by omega)
    rw [he i hi,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end J2.ThreeEightyFour.Twelve
