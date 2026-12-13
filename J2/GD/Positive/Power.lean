module

public import J2.GD.Positive.Part

/-! # Positive parts agree with ordinary coefficient matching -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n D : ℕ} {f g : Polynomial K}

theorem theta_power (f g : Polynomial K) (m : ℕ) (hn : 0 < n) :
    theta m 1 f (g^n-f^m) = g^(n-1)*theta m n f g := by
  have hg : g^(n-1)*g = g^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [theta_eq,theta_eq,Nat.cast_one,map_sub,derivative_pow g,C_eq_natCast]
  linear_combination X*scaled_derivative_pow f m - X*(m:Polynomial K)*derivative f*hg

/-- Matching the coefficients through the constant term. When n=1
the error is required to vanish identically. -/
def Match (n D : ℕ) (F g : Polynomial K) : Prop :=
  g^n-F = 0 ∨ (g^n-F).natDegree < (n-1)*D

theorem monic_difference (hf : f.Monic) (hg : g.Monic) (he : g.natDegree = f.natDegree)
    (hn : g-f ≠ 0) : (g-f).natDegree < f.natDegree := by
  rw [← he]
  exact natDegree_lt_natDegree hn (degree_sub_lt_left
    (by rw [degree_eq_natDegree hg.ne_zero,degree_eq_natDegree hf.ne_zero,he])
    hg.ne_zero (hg.leadingCoeff.trans hf.leadingCoeff.symm))

variable [CharZero K]

theorem part_iff (hn : 0 < n) (hf : f.Monic) (hd : 0 < f.natDegree)
    (hr : m*f.natDegree = n*D) (hg : g.Monic) (he : g.natDegree = D) :
    Part m n D f g ↔ Match n D (f^m) g := by
  have hp := theta_power f g m hn
  have hnz := pow_ne_zero (n-1) hg.ne_zero
  by_cases hz : g^n-f^m = 0
  · have ht : theta m n f g = 0 := by
      rw [hz,theta_eq m 1] at hp
      simp only [map_zero,mul_zero,zero_mul,sub_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left hnz
    exact iff_of_true ⟨hn,hr,hg,he,by rw [ht,natDegree_zero]; exact hd⟩ (.inl hz)
  have he' : (g^n).natDegree = (f^m).natDegree := by rw [natDegree_pow,natDegree_pow,he,hr]
  have hl := monic_difference (hf.pow m) (hg.pow n) he' hz
  rw [natDegree_pow] at hl
  obtain ⟨hu,ht⟩ := theta_degree (m := m) (n := 1) hf.ne_zero hz
    (by rw [one_mul]; exact hl.ne')
  rw [hp] at hu ht
  rw [natDegree_mul hnz (right_ne_zero_of_mul hu),natDegree_pow,he] at ht
  constructor
  · intro h; have := h.low; exact .inr (by omega)
  · intro h
    exact ⟨hn,hr,hg,he,by have := h.resolve_left hz; omega⟩

theorem Part.matching (h : Part m n D f g) (hf : f.Monic) : Match n D (f^m) g :=
  (part_iff h.den hf (Nat.zero_le _ |>.trans_lt h.low) h.ratio h.monic h.degree).mp h

theorem root_exists (hn : 0 < n) (hf : f.Monic) (hd : f.natDegree = n*D) :
    ∃ g, g.Monic ∧ g.natDegree = D ∧ Match n D f g := by
  by_cases h₀ : D = 0
  · rw [h₀,mul_zero] at hd
    have he : f = 1 := by
      have h₁ := hf.coeff_natDegree
      rw [hd] at h₁
      rw [eq_C_of_natDegree_eq_zero hd,h₁,map_one]
    exact ⟨1,monic_one,h₀ ▸ natDegree_one,.inl (by rw [he,one_pow,sub_self])⟩
  have hp : 0 < f.natDegree := hd.symm ▸ Nat.mul_pos hn (Nat.pos_of_ne_zero h₀)
  obtain ⟨g,h⟩ := part_exists (m := 1) hn (by rw [one_mul]; exact hd) hp
  exact ⟨g,h.monic,h.degree,by simpa only [pow_one] using h.matching hf⟩

end J2.GD
