module

public import J2.TripleSpectrum.Parity
public import J2.TripleSpectrum.Compare

/-! # The depressed cubic section and the ninth order obstruction -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}
    {f : ℕ → K}

/-- Translation removes the linear coefficient from a cubic section. -/
theorem Expansion.depress (g : Expansion U V H F T f) (t : K) :
    fixed (1-C ((coeffX H 1).eval t)*X) 3 (point t U) =
      1+C (3*((coeffX H 2).eval t))*X^2+
        C (3*((coeffX H 3+coeffX H 1*coeffX H 2).eval t))*X^3 := by
  have h₀ := coeffX_eq g.cube (by decide : 0 < 10)
  have h₁ := coeffX_eq g.cube (by decide : 1 < 10)
  have h₂ := coeffX_eq g.cube (by decide : 2 < 10)
  have h₃ := coeffX_eq g.cube (by decide : 3 < 10)
  simp only [fixed,Finset.sum_range_succ,Finset.sum_range_zero,point_coeff,h₀,h₁,h₂,h₃]
  norm_num [show H^3 = H*H*H by ring,coeffX_mul,Finset.sum_range_succ,g.unit,map_ofNat]
  ring

theorem conflict [CharZero K] (h : Regular A B U V z J) (g : Expansion U V H (C J*cubic z) T f)
    (h₂ : (coeffX H 2).eval z = (coeffX H 2).eval 0)
    (h₃ : (coeffX H 3+coeffX H 1*coeffX H 2).eval z =
      (coeffX H 3+coeffX H 1*coeffX H 2).eval 0) : False := by
  obtain ⟨L,hL⟩ := change ((coeffX H 1).eval z)
  obtain ⟨S,hS⟩ := change ((coeffX H 1).eval 0)
  refine primitive h.jn h.zn g.ninth (compare h g ?_ ?_ hL hS ?_)
  · simp [IsRoot,cubic]
  · simp [IsRoot,cubic]
  rw [g.depress,g.depress,h₂,h₃]

end J2.TripleSpectrum
