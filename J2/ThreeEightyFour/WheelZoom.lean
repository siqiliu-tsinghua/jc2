module

public import J2.ThreeEightyFour.WheelPlace
public import J2.ThreeEightyFour.WheelEnd
import J2.Approx.Window
import J2.Coefficients.Odd
import J2.Residue.ReadZoom
import J2.Local.Change

/-! # The angle of slope 7/4 with the corrected spectrum and the fourth residue -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private theorem height {m : ℕ} (hp : Bound (inward 7 4) P (-((7:ℤ)*m)))
    (ht : entry P 0 m ≠ 0) :
    Bound (dir (-1) 7) (focus 7 4 m P) (7*(m:ℤ)) ∧
    (border (focus 7 4 m P)).natDegree = m := by
  have hn : border P ≠ 0 := by
    intro he
    rw [← coeffX_coeff,coeffX_zero,he,coeff_zero] at ht
    exact ht rfl
  have hh := (Cluster.top hp (by decide) hn).bound
  refine ⟨hh,le_antisymm ?_ (le_natDegree_of_ne_zero ?_)⟩
  · rw [← coeffX_zero]
    exact hh.coeffX_le (by decide) (by push_cast; omega)
  · rw [← coeffX_zero,coeffX_coeff,hp.focus_read (by decide) (q := 0) (by simp)]
    exact ht

omit [CharZero K] [IsAlgClosed K] in
private theorem Placed.spectrum (h : Placed P Q J z a w) :
    Bound (dir (-1) 7) (focus 7 4 12 Q^3-focus 7 4 9 P^4) 204 := by
  have hp : Bound (inward 7 4) P (-((7:ℤ)*↑(9:ℕ))) := h.p
  have hq : Bound (inward 7 4) Q (-((7:ℤ)*↑(12:ℕ))) := h.q
  have hs : Bound (inward 7 4) (Q^3-P^4) (-((7:ℤ)*↑(36:ℕ))) := (hq.pow 3).sub (hp.pow 4)
  have he : focus 7 4 12 Q^3-focus 7 4 9 P^4 = focus 7 4 36 (Q^3-P^4) := by
    rw [← hq.focus_power,← hp.focus_power]
    unfold focus
    rw [map_sub]
  rw [he]
  intro n hn
  obtain ⟨d,hd,rfl⟩ := reindex_hit hn
  change wt (dir (-1) (↑(7:ℕ))) _ ≤ 204
  rw [Cluster.weight (hs d hd)]
  have hl := x_order_le h.spec hd
  norm_num
  omega

omit [CharZero K] [IsAlgClosed K] in
private theorem Placed.moment (h : Placed P Q J z a w) :
    ∃ T : Plane K, AtIndex (focus 7 4 9 P) T 9 512 4 0 ∧
      border T = C z*border (focus 7 4 12 Q) ∧
      coeffX T 4 = C z*coeffX (focus 7 4 12 Q) 4+C a*border (focus 7 4 12 Q) := by
  let V := focus 7 4 12 Q
  let D := shiftY 2 w+MvPolynomial.C z+MvPolynomial.C a*x K
  have he : zoom 7 4 D*V = MvPolynomial.C z*V+MvPolynomial.C a*(x K^4*V)+
      x K^7*((y K+MvPolynomial.C w*x K)*V) := by
    simp [D,zoom,shiftY]
    ring
  refine ⟨zoom 7 4 D*V,h.hv.zoom_to (by decide) (by decide : 0 < 7)
    (by decide : 0 < 4) h.p (n := 84) ?_ (by decide) (by decide),?_,?_⟩
  · rw [map_mul,zoom_eq (m := 84) h.q,mul_left_comm]
    rfl
  · rw [he]
    simp [V]
  · rw [he,coeffX_add,coeffX_add,coeffX_scale,coeffX_scale,
      show coeffX (x K^4*V) 4 = border V by simpa using coeffX_pad V 4 0,
      coeffX_vanish (dvd_mul_right _ _) (by decide : 4 < 7),add_zero]

omit [IsAlgClosed K] in
theorem Placed.toAngle (h : Placed P Q J z a w) :
    Angle (focus 7 4 9 P) (focus 7 4 12 Q) (4*J) z a := by
  have hp : Bound (inward 7 4) P (-((7:ℤ)*↑(9:ℕ))) := h.p
  obtain ⟨hh,hd⟩ := height h.p h.pTop
  refine ⟨mul_ne_zero (by norm_num) h.nz,h.an,hd,(height h.q h.qTop).2,?_,hh,
    h.spectrum,?_,?_,?_,h.moment⟩
  · simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using!
        (grid_one P).zero_child (a := 7) (b := 4) hp
  · have he := inward_source (a := 7) (b := 4) h.p h.q h.jac
    norm_num at he
    rw [map_mul]
    exact he
  · rw [hp.focus_read (by decide) (q := 2) (by decide)]
    exact h.centered
  · rw [hp.focus_read (by decide) (q := 1) (by decide),
      hp.focus_read (by decide) (q := 0) (by decide)]
    exact h.link

end J2.ThreeEightyFour.Wheel
