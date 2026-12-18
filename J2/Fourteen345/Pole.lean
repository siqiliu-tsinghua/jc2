module

public import J2.Fourteen345.Angular
public import J2.Poles.Isolated
public import J2.Residue.AtFace
public import J2.Moment.BoxQuotient

/-! # Pole bound at an isolated fourteenfold site of height 15 or 18 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {A : K[X]}

theorem pole {m n a : ℕ} (g : Branch P Q H z n 4 5 a m 3 1 3 2 14)
    (hdeg : m = 15 ∨ m = 18)
    (hc : ((Sieve.Edge.mk a m 3 1 3 2 14).corners 4 5).all (fun t =>
      decide (t.2.sum < 14+14) && t.2.all fun i => decide (i ≤ 1 ∨ i = 14)) = true)
    (hp : Top (axis 1) P (↑(4*m:ℕ))) (hr : Fraction P Q (4*m) A R) (ha : A*slice P (4*m) ≠ 0) :
    slice R (4*m-1) ≠ 0 ∧ (A*slice P (4*m)).rootMultiplicity 0 ≤ (slice R (4*m-1)).rootMultiplicity 0+3 := by
  obtain ⟨U,V,T,W,J,h,t,hb,hx⟩ := g.face_piece hp (by omega)
    (e := 6) rfl (N := 128) (by decide) hr
  have hm := isolated g (l := 1) (by decide) hc (h.translate (z^3))
  obtain ⟨f,g,u,w,c,s⟩ := site_of_degree hm.toFace hm.root hdeg
  have hv (i : ℕ) (hi : i ≤ 5) : Value (center (z^3) U) (center (z^3) V) 56 128 i
      ((slice W (4*m-1)).coeff i) := by
    rw [slice_coeff,← shift_entry t.low (by omega) (z^3)]
    simpa only [pow_zero,one_mul] using hm.value (j := 0) (B := center (z^3) T) (N := 128) (R := center (z^3) W)
      (by simpa only [pow_zero,one_mul] using t.shift (z^3))
      (by rw [border_center,hb,border_center]) (by decide) (by omega) hi (by decide) (by decide) (by decide)
  have hd : X^3 ∣ slice W (4*m-1) := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    exact (hv i (by omega)).early (by decide) s.tie.ap s.tie.bp
      s.tie.first s.tie.second (by omega) (by decide)
  have hn := s.nonzero (v := (slice W (4*m-1)).coeff 3) (Or.inl rfl) (j := 0) rfl (s.leading rfl (by decide)
    (by simpa only [pow_zero,one_mul] using hv 3 (by decide)))
  obtain ⟨hn',ho⟩ := hx.ramified_order (by decide) ha (by decide : 3 < 128) hd hn
  exact ⟨hn',by norm_num at ho; omega⟩

end J2.Fourteen345
