module

public import J2.Orbit360.Contour
public import J2.Residue.Linear

/-! # The low angular rows of a weighted fraction -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Residue

variable {K : Type*} [Field K] {P Q R B V H Z T U : Plane K}
    {a b m n i j k l t r N M : ℕ} {c v : K} {w : Weight} {e : ℤ}


variable {G : Plane K} {p q d : ℕ} {α β : K}

theorem change_value (h : Value P Q m N i v) (hm : 0 < m) (ha : α ≠ 0) (β : K) :
    Value (MvPolynomial.C α*P) (MvPolynomial.C β*Q) m N i (β/α*v) := by
  have hh := h.scale hm (one_ne_zero : (1:K) ≠ 0) ha (t := 1) (b := α) (by simp)
  simpa only [dilate,map_one,one_mul,subst_id,AlgHom.id_apply,pow_zero,Nat.add_zero,
    ← mul_assoc,← map_mul,div_mul_cancel₀ _ ha] using hh.pad (β/α) 0

theorem change_power (h : Value (P^p) (G*Q^q) m N i v) (hm : 0 < m) (ha : α ≠ 0) (β : K) :
    Value ((MvPolynomial.C α*P)^p) (G*(MvPolynomial.C β*Q)^q) m N i (β^q/α^p*v) := by
  rw [mul_pow,mul_pow,← map_pow,← map_pow,mul_left_comm]
  exact change_value h hm (pow_ne_zero p ha) _

theorem ang_power (hp : Bound (inward a b) P (-(m:ℤ))) (p : ℕ) :
    ang a b (p*m) (P^p) = ang a b m P ^ p := by
  rw [ang,Nat.cast_mul,← mul_neg,hp.reindex_pow]; rfl

theorem weighted_ratio (h : Value (P^p) (G*Q^q) (p*m) N i v) (hm : 0 < p*m) (ha : 0 < a)
    (hp : Bound (inward a b) P (-(↑(a*m:ℕ):ℤ)))
    (hq : Bound (inward a b) Q (-(↑(a*n:ℕ):ℤ)))
    (hg : Bound (inward a b) G (-(d:ℤ)))
    (hc : x K^(r+1) ∣ ang a b d G-MvPolynomial.C c)
    (he : d+q*(a*n)+r = b*i+a*(p*m-1))
    (hn : a*(p*m)+(d+q*(a*n)+r+i+1) ≤ b*N) :
    ∃ L, Ratio (ang a b (a*m) P^p) (MvPolynomial.C c*ang a b (a*n) Q^q) L r i ∧
      entry L r i = v := by
  have h₁ : Bound (inward a b) (P^p) (-(↑(a*(p*m):ℕ):ℤ)) := by
    rw [mul_left_comm a p,Nat.cast_mul,← mul_neg]; exact hp.pow _
  have h₂ : Bound (inward a b) (Q^q) (-(↑(q*(a*n):ℕ):ℤ)) := by
    rw [Nat.cast_mul,← mul_neg]; exact hq.pow _
  have h₃ : Bound (inward a b) (G*Q^q) (-(↑(d+q*(a*n):ℕ):ℤ)) := by
    rw [Nat.cast_add,neg_add]; exact hg.mul h₂
  obtain ⟨L,hL,hr⟩ := ratio h hm ha h₁ h₃ he hn
  refine ⟨L,?_,hr⟩
  intro u hu j hj
  have hx := hL u hu j hj
  rw [mul_left_comm a p,ang_power hp,ang_mul hg h₂,ang_power hq] at hx
  rw [hx,← sub_eq_zero,← entry_sub,← sub_mul]
  exact x_dvd_entry (dvd_mul_of_dvd_left hc _) (by omega) _

theorem late_two (h : (border G).eval 0 = c) : x K^2 ∣ ang 3 2 0 G - MvPolynomial.C c := by
  have hh : Bound (inward 3 2) (G-MvPolynomial.C c) (-2) := by
    intro d hd
    rw [wt_inward]
    by_contra! hn
    have he : d = idx 0 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    rw [he] at hd
    apply MvPolynomial.mem_support_iff.mp hd
    rw [← border_coeff,map_sub,border_C,Polynomial.coeff_zero_eq_eval_zero]
    simp [h]
  refine ⟨ang 3 2 2 (G-MvPolynomial.C c),?_⟩
  have hu := ang_unpad (a := 3) (b := 2) (n := 2) hh
  simpa [ang,map_sub,reindex_C] using hu

theorem carry {E F : ℕ}
    (path : Shifts E F N n P Q U V) (h : Value (P^p) (G*Q^q) m M i v) (hm : 0 < m) :
    ∃ W, border W = border G ∧ Value (U^p) (W*V^q) m M i v := by
  induction path with
  | refl => exact ⟨G,rfl,h⟩
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨W,he,hw⟩ := ih
    have hh := hw.shift hm t.ap z
    rw [map_pow,map_mul,map_pow] at hh
    exact ⟨_,(border_shear W t.ap z).trans he,hh⟩

end J2.Orbit360
