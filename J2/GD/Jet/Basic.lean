module

public import J2.GD.Positive.Power
public import J2.Univariate.Reverse

/-! # Finite normalized fractional powers in the local polynomial ring -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n q D : ℕ} {f g : Polynomial K}

/-- `g` represents the normalized expansion of `f^(m/n)` modulo X^q. -/
structure Jet (m n q : ℕ) (f g : Polynomial K) : Prop where
  den : 0 < n
  base : f.eval 0 = 1
  value : g.eval 0 = 1
  agree : X^q ∣ g^n-f^m

theorem reverse_origin (hf : f.Monic) : f.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,hf.leadingCoeff]

theorem Match.reverse (h : Match n D f g) (hn : 0 < n)
    (hd : f.natDegree = n*D) (hg : g.natDegree = D) :
    X^(D+1) ∣ g.reverse^n-f.reverse := by
  rw [← reverse_pow]
  apply X_pow_dvd_iff.mpr
  intro i hi
  have h₁ := Nat.le_mul_of_pos_left D hn
  rw [coeff_sub,coeff_reverse,coeff_reverse,natDegree_pow,hg,hd,revAt_le (by omega),
    ← coeff_sub]
  rcases h with h|h
  · rw [h,coeff_zero]
  rw [Nat.sub_mul,one_mul] at h
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem reflected_monic (hf : f.eval 0 = 1) (hd : f.natDegree ≤ D) :
    (f.reflect D).Monic ∧ (f.reflect D).natDegree = D ∧ (f.reflect D).reverse = f := by
  have he : (f.reflect D).coeff D = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,hf]
  have hh := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_le.trans
    (max_le le_rfl hd)) (he.trans_ne one_ne_zero)
  exact ⟨by rw [Monic,← coeff_natDegree,hh,he],hh,by rw [reverse,hh,reflect_reflect]⟩

theorem Jet.lower (h : Jet m n q f g) {j : ℕ} (hj : j ≤ q) : Jet m n j f g :=
  ⟨h.den,h.base,h.value,(pow_dvd_pow X hj).trans h.agree⟩

variable [CharZero K]

theorem Part.jet (h : Part m n D f g) (hf : f.Monic) :
    Jet m n (D+1) f.reverse g.reverse := by
  refine ⟨h.den,reverse_origin hf,reverse_origin h.monic,?_⟩
  rw [← reverse_pow f]
  exact (h.matching hf).reverse h.den (by rw [natDegree_pow,h.ratio]) h.degree

theorem jet_exists (m q : ℕ) (hn : 0 < n) (hf : f.eval 0 = 1) :
    ∃ g, Jet m n q f g := by
  let D := (f^m).natDegree + q
  obtain ⟨hm,hd,hr⟩ := reflected_monic
    (show (f^m).eval 0 = 1 by rw [eval_pow,hf,one_pow])
    ((Nat.le_add_right _ q).trans (Nat.le_mul_of_pos_left D hn))
  obtain ⟨g,hg,he,hg'⟩ := root_exists hn hm hd
  have hh := hg'.reverse hn hd he
  rw [hr] at hh
  exact ⟨g.reverse,hn,hf,reverse_origin hg,
    (pow_dvd_pow X (show q ≤ D+1 by unfold D; omega)).trans hh⟩

end J2.GD
