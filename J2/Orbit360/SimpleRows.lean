module

public import J2.Orbit360.AngularJac
public import J2.Orbit360.WeightedRatio

/-! # Cancellation of the next trace at a simple satellite -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


variable {E G L A : Plane K}

structure Few (E : Plane K) (n : ℕ) : Prop where
  top : entry E 0 0 = 1
  shape : ∀ i j, (¬ ∃ k, n+i = 2*j+3*k) → entry E i j = 0

theorem few (hp : Bound (inward 3 2) P (-(↑(3*m:ℕ):ℤ)))
    (he : (border P).coeff m = 1) : Few (ang 3 2 (3*m) P) (3*m) := by
  refine ⟨?_,fun i j h => not_ne_iff.mp (mt (ang_hit (a := 3) (b := 2) hp) h)⟩
  rw [ang_read (a := 3) (b := 2) hp (by decide) (j := m) (by simp),entry,← border_coeff,he]

theorem Few.left (h : Few E 9) :
    ∃ e c d : K,
      (∀ j, entry E 0 j = if j = 0 then 1 else if j = 3 then e else 0) ∧
      (∀ j, entry E 1 j = if j = 2 then c else if j = 5 then d else 0) := by
  refine ⟨entry E 0 3,entry E 1 2,entry E 1 5,fun j => ?_,fun j => ?_⟩
  all_goals split_ifs <;> first | subst j; exact h.top | subst j; rfl | exact h.shape _ _ (by omega)

theorem Few.right (h : Few G 12) :
    ∃ u w b a : K,
      (∀ j, entry G 0 j = if j = 0 then 1 else if j = 3 then u else if j = 6 then w else 0) ∧
      (∀ j, entry G 1 j = if j = 2 then b else if j = 5 then a else 0) := by
  refine ⟨entry G 0 3,entry G 0 6,entry G 1 2,entry G 1 5,fun j => ?_,fun j => ?_⟩
  all_goals split_ifs <;> first | subst j; exact h.top | subst j; rfl | exact h.shape _ _ (by omega)

variable [CharZero K] {J z : K}

set_option maxHeartbeats 1200000 in
theorem simple_rows (hp : Few E 9) (hq : Few G 12) (hn : J ≠ 0)
    (hj : ∀ i j, bracket 9 12 2 (entry E) (entry G) i j = if i = 0 ∧ j = 9 then 3*J else 0)
    (hL : Ratio (E^2) (MvPolynomial.C z*G^2) L 1 5)
    (hA : Ratio G (MvPolynomial.C z*E^2) A 1 5) :
    entry L 1 5 + 2*entry A 1 5 = 0 := by
  obtain ⟨e,c,d,h₀,h₁⟩ := hp.left
  obtain ⟨u,w,b,a,g₀,g₁⟩ := hq.right
  have j₃ := hj 0 3
  have j₆ := hj 0 6
  have j₉ := hj 0 9
  have j₈ := hj 1 8
  norm_num [bracket,Finset.sum_range_succ,h₀,h₁,g₀,g₁] at j₃ j₆ j₉ j₈
  have hu : u = 4*e/3 := by linear_combination -j₃/9
  have hw : w = e*u/6 := by linear_combination -j₆/18
  have he : u ≠ 0 := by
    rintro rfl
    simp at hw
    apply hn
    linear_combination -j₉/3-2*e*hw
  have hd : 3*d = e*c := by
    apply mul_left_cancel₀ he
    linear_combination j₈/2 + 6*c*hw
  have l₀ := hL 0 (by decide) 0 (by decide)
  have l₃ := hL 0 (by decide) 3 (by decide)
  have l₂ := hL 1 (by decide) 2 (by decide)
  have l₅ := hL 1 (by decide) 5 (by decide)
  have a₀ := hA 0 (by decide) 0 (by decide)
  have a₃ := hA 0 (by decide) 3 (by decide)
  have a₂ := hA 1 (by decide) 2 (by decide)
  have a₅ := hA 1 (by decide) 5 (by decide)
  simp only [entry_scale] at l₀ l₃ l₂ l₅ a₀ a₃ a₂ a₅
  norm_num [sq,entry_mul,Finset.sum_range_succ,h₀,h₁,g₀,g₁] at l₀ l₃ l₂ l₅ a₀ a₃ a₂ a₅
  rw [l₀] at l₃ l₂ l₅
  rw [a₀] at a₃ a₂ a₅
  linear_combination l₅ + 2*a₅ -2*e*l₂ -2*c*l₃ - 2*u*a₂ - 2*b*a₃ +
    z*((6*b-8*c)*hu+2/3*hd)

end J2.Orbit360
