module

public import J2.Eight360.Relay
public import J2.Eight360.Voices

/-! # Transport of the residue and all four additional moments -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {α β c v : K} {B R : Plane K}
variable [CharZero K] [IsAlgClosed K]

theorem Relay.focus (t : Relay P Q f J α β) (hj : j ≤ 4)
    (g : Piece (outerP P) (y K^j*outerQ Q) B R 60 500)
    (hB : border B = border (outerP P)) (hi : i ≤ 31+j) :
    Value (outerP P) (y K^j*outerQ Q) 54 500 i (entry R i 59) := by
  have hz := hB.symm ▸ t.order
  have hs (x : K) (hx : x ≠ 0) (ho : 0 < (border B).rootMultiplicity x) :
      3*((border B).rootMultiplicity x:ℤ) ≤ 60 ∧
      ((60:ℤ)+i-90)*((border B).rootMultiplicity x:ℤ) < 60 := by
    have h₀ := Cover.two_orders g.monic.border_monic.ne_zero hx
    rw [g.monic.border_degree,hz] at h₀
    exact ⟨by omega, (mul_le_mul_of_nonneg_right (by omega : (60:ℤ)+i-90 ≤ 5)
      (by omega)).trans_lt (by omega)⟩
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
    g.select_power hz (by decide) (by decide) (i := i) (by norm_num; omega)
      (t.source.multiple (y K^j)) hs

theorem Relay.carry (t : Relay P Q f J α β) (hj : j ≤ 4)
    (g : Piece (outerP P) (y K^j*outerQ Q) B R 60 500)
    (hB : border B = border (outerP P)) (hi : i ≤ 31+j)
    (hv : ∀ {B R : Plane K} {i}, Piece (fromP α P) (y K^j*fromQ β Q) B R 54 30 →
      i ≤ 3 → border B = border (fromP α P) → entry R i 53 = if i = 3 then v else 0) :
    entry R i 59 = if i = 31+j then α/β*v else 0 := by
  obtain ⟨hp,hp'⟩ := between (m := 60) (n := 6) t.fourth t.upper (k := 54) (by decide)
  obtain ⟨hq,hq'⟩ := between_y t j
  have h₁ := t.focus hj g hB hi
  have h₂ : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (outerP P) (-((↑(1:ℕ):ℤ)*↑(54:ℕ))) := by
    rw [Nat.cast_one,one_mul]; exact hp
  have h₃ : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (y K^j*outerQ Q)
      (-((↑(1:ℕ):ℤ)*↑(81+j:ℕ))) := by
    rw [Nat.cast_one,one_mul]; exact hq
  by_cases hl : i < 28+j
  · rw [ite_eq_right (by omega)]
    exact h₁.early (by decide) (by decide) (by decide) h₂ h₃ (by norm_num; omega) (by norm_num; omega)
  have hw := h₁.next (by decide) (by decide) (by decide) h₂ h₃ (M := 30) (j := i-(28+j))
    (by norm_num; omega) (by norm_num; omega)
  change reindex (inward 1 1) (-(↑(54:ℕ):ℤ)) 1 (outerP P) = left P at hp'
  rw [Nat.cast_one,one_mul,one_mul,hp',hq'] at hw
  have he := hw.scale t.ha β
  rw [mul_left_comm (MvPolynomial.C β)] at he
  obtain ⟨D,S,hs,he⟩ := he
  have hD : border D = border (fromP α P) := by
    apply hs.border_of_degree (by decide) _ _ (one_ne_zero : (1:K) ≠ 0) (by rw [map_one,one_mul])
    · rw [t.inner.first]; exact t.inner.monic.pow _
    rw [t.inner.first,natDegree_pow,t.inner.degree]
  change entry S (i-(28+j)) 53 = _ at he
  rw [hv hs (by omega) hD] at he
  simp only [show i-(28+j) = 3 ↔ i = 31+j by omega] at he
  apply mul_left_cancel₀ (div_ne_zero t.hb t.ha)
  rw [← he]
  split
  · rw [← mul_assoc,div_mul_div_cancel₀ t.ha,div_self t.hb,one_mul]
  rw [mul_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem nonzero.scale {g : ℕ → K} (t : nonzero h g) (hv : v ≠ 0) :
    nonzero h (fun i => v*g i) := by
  change (v • Matrix.of (fun r s : Fin h => g (r.val+s.val))).det ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hv) t

theorem Relay.tight (t : Relay P Q f J α β) (hh : 1 ≤ h) (hh' : h ≤ 3)
    (hl : Leading (outerP P) (outerQ Q) 500 h (31*h+1*h*(h-1))) :
    Tight (atInfinity 240 P) (atInfinity 360 Q) h :=
  t.toInput.tight hh hh' t.fourth t.fourth' t.norm hl
    (by interval_cases h <;> decide)

theorem Relay.reach (t : Relay P Q f J α β) (s : Octuple.Trio f z w u) :
    Reach (atInfinity 240 P) (atInfinity 360 Q) (fromP α P) (fromQ β Q) z w u := by
  intro a b c ha hb hc h hh hh' hn
  apply t.tight hh hh'
  apply leading_of hh hh' (hn.scale (div_ne_zero t.ha t.hb))
  intro B L g he j hj
  obtain ⟨R,hR,hL⟩ := g j hj
  rw [one_mul]
  apply at_of
  intro i hi
  rw [← hL,slice_coeff]
  exact t.carry hj hR he hi (fun hw hu hB => Octuple.marked t.inner s ha hb hc hw hu hB)

end J2.Eight360
