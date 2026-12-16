module

public import J2.TwoRows.Marks
public import J2.MomentOrder.Lower

/-! # An equal split of the second determinant forces both roots to last one full step -/

@[expose] public section
noncomputable section
namespace J2.TwoRows
open Polynomial Residue Moment Minors

variable {K : Type*} [Field K] {P Q R S D : Plane K} {T : ℕ → Plane K}
    {f g u L : K[X]} {i j m n d k γ : ℕ} {a : K}
variable {M : ℕ → K[X]} {z : K} {E F N p q : ℕ} {c : ℤ}

private theorem drop (h : Minors.Order E E F p i) (he : 0 < E) :
    p*p+p*F ≤ p*E+i := by
  have hv := le_of_mul_le_mul_right h (Int.natCast_pos.mpr he)
  exact_mod_cast (show (p:ℤ)*p+p*F ≤ p*E+i by omega)

theorem split_index (he : 0 < E) (hp : p+q = 2)
    (hi : i+j+2*E = 2*F+2) (hu : Minors.Order E E F p i)
    (hv : Minors.Order E E F q j) : p = 1 ∧ i+E = F+1 := by
  have := drop hu he
  have := drop hv he
  have h₁ : p ≤ 2 := by omega
  have h₂ : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> omega

theorem one_piece [CharZero K] [IsAlgClosed K] (t : Minors.Table P Q D E N 1 M)
    (he : 0 < E) (hz : border D = (X-C z)^E) (hs : Source P Q E F c)
    (hc : c*E ≤ E) (hn : i+2*E < N) (hi : i+E = F+1)
    {I J : Fin 1 → ℕ} (hI : ∀ r, I r ≤ 1) (hJ : ∀ s, J s ≤ 1)
    (ha : (block M I J).det.coeff i ≠ 0) :
    Bound (inward 1 1) (center z P) (-(E:ℤ)) := by
  rw [Matrix.det_fin_one] at ha
  obtain ⟨R,hR,hr⟩ := t (I 0+J 0) (by have := hI 0; have := hJ 0; omega)
  change (M (I 0+J 0)).coeff i ≠ 0 at ha
  rw [← hr,slice_coeff] at ha
  exact (hR.shift z).power_sharp he (by rw [border_center,hz,pow_comp];simp)
    hn (by rwa [shift_entry hR.low he]) ((hs.multiple _).centered z) hc he
    (by rw [show (E:ℤ)+i-F = 1 by omega,one_mul])

theorem half [CharZero K] [IsAlgClosed K] (t : Minors.Table P Q P (E+E) N 1 M)
    (he : 0 < E) (hz : (border P).rootMultiplicity z = E) (hs : Source P Q E F c)
    (hc : c*↑(E+E:ℕ) ≤ E) (hi : i+2*E = 2*F+2) (hn : i+5*E < N)
    (ha : (block M (Fin.val : Fin 2 → ℕ) Fin.val).det.coeff i ≠ 0) :
    Bound (inward 1 1) (center z P) (-(E:ℤ)) := by
  have hw (r : Fin 2) : r.val ≤ 1 := by omega
  obtain ⟨p,q,j,n,r,s,w,x,D,G,A,H,hp,hj,td,tg,hd,_,ha',hb'⟩ :=
    t.select he he hz (by omega) hw hw ha
  have h₀ : c*E ≤ E := less_count hc (by omega)
  have h₁ := td.order he (MomentOrder.ratio_of_source hs) h₀
    (by have := Nat.mul_le_mul_right E (show p+2*1+1 ≤ 5 by omega); omega)
    (fun a => hw (r a)) (fun a => hw (s a)) ha'
  have h₂ := tg.order he (MomentOrder.ratio_of_source hs) h₀
    (by have := Nat.mul_le_mul_right E (show q+2*1+1 ≤ 5 by omega); omega)
    (fun a => hw (w a)) (fun a => hw (x a)) hb'
  obtain ⟨rfl,ht⟩ := split_index he hp (by omega) h₁ h₂
  exact one_piece td he hd hs h₀ (by omega) ht (fun a => hw (r a)) (fun a => hw (s a)) ha'

end J2.TwoRows
