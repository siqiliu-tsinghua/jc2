module

public import J2.Sixfold.Linear.Discriminant

/-! # Excluding the linear first split of a root of order six -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear
open Polynomial Twisted

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}
    {b c d e f m : Polynomial K} {A : K}

theorem Rows.impossible (h : Rows b c d e f m A) : False := by
  obtain ⟨w,hw,rfl⟩ := h.fixed
  obtain ⟨k,t,rfl,rfl,rfl,rfl,hr⟩ := h.shape
  have hh := h.top
  rw [j₂,hr] at hh
  have hd : (disc w k t).natDegree = 5 := h.degree
  rcases choice hw hh with he|⟨z,hz,rfl⟩
  · exact no_quadratic hw he hd
  have hm := h.mark
  simp only [eval_sub,eval_mul,eval_neg,eval_ofNat,eval_pow,eval_C] at hm
  exact no_constant hw hz (condition hw hz hm) hd

theorem exclude (g : Raw P Q 3 X) : False := by
  obtain ⟨S,T,L,m,A,B,D,h⟩ := g.small simple_X (by decide)
  exact (rows h).impossible

end J2.Sixfold.Linear
