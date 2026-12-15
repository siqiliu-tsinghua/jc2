module

public import J2.GD.Jet.Amplitude

/-! # Compression of a resonant solution of the variational GD equation -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {f F s N : K[X]} {u : K} {m n b d q : ℕ}

theorem expand_dvd_pow (b : ℕ) (h : X^d ∣ f) :
    X^(b*d) ∣ expand K b f := by
  have hx := map_dvd (expand K b) h
  rwa [map_pow,expand_X,← pow_mul] at hx

theorem theta_left_scale (u : K) (m n : ℕ) (f N : K[X]) :
    theta m n (C u*f) N = C u*theta m n f N := by
  simp only [theta_eq,derivative_C_mul]
  ring

variable [CharZero K]

theorem Jet.resonance (h : Jet m n q f s) (hd : d ≤ q) (hb : 0 < b)
    (hu : u ≠ 0) (hn : N.natDegree ≤ b*d)
    (ht : X^(b*d) ∣ theta m n (C u*expand K b f) N) :
    ∃ (F V : K[X]) (c : K), N = expand K b F ∧ F.natDegree ≤ d ∧
      F-C c*s = X^d*V ∧ X^d ∣ theta m n f F := by
  let c := N.eval 0
  have h₀ : (expand K b f).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_expand hb,ite_eq_left (dvd_zero _),Nat.zero_div,
      coeff_zero_eq_eval_zero,h.base]
  have h₁ : (N-C c*expand K b s).eval 0 = 0 := by
    have he : (expand K b s).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero,coeff_expand hb,ite_eq_left (dvd_zero _),Nat.zero_div,
        coeff_zero_eq_eval_zero,h.value]
    rw [eval_sub,eval_mul,eval_C,he,mul_one,sub_self]
  have hj := (pow_dvd_pow X hd).trans h.theta_eq
  have ha : Agree (b*d) N (C c*expand K b s) := by
    apply (theta_dvd_iff (m := m) h₀ h₁ h.den).mp
    rw [← xpow_cancel (show (C u).eval 0 ≠ 0 by rwa [eval_C]),← theta_left_scale,theta_sub,
      theta_expanded]
    exact dvd_sub ht (dvd_mul_of_dvd_right (expand_dvd_pow b hj) _)
  let F := contract b N
  have he : N = expand K b F := by
    ext i
    rw [coeff_expand hb]
    split
    · rename_i hi
      rw [show F = contract b N from rfl,coeff_contract hb.ne',Nat.div_mul_cancel hi]
    rename_i hi
    rcases lt_or_ge i (b*d) with h'|h'
    · rw [ha.coeff h',coeff_C_mul,coeff_expand hb,ite_eq_right hi,mul_zero]
    exact coeff_eq_zero_of_natDegree_lt
      (hn.trans_lt (lt_of_le_of_ne h' (by rintro rfl; exact hi (dvd_mul_right ..))))
  have hu' : X^d ∣ F-C c*s := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hh := ha.coeff (i := i*b) (by rw [mul_comm i b]; exact Nat.mul_lt_mul_of_pos_left hi hb)
    rw [he,coeff_expand_mul hb,coeff_C_mul,coeff_expand_mul hb] at hh
    rw [coeff_sub,coeff_C_mul,hh,sub_self]
  obtain ⟨V,hV⟩ := hu'
  refine ⟨F,V,c,he,?_,hV,?_⟩
  · rw [he,natDegree_expand,mul_comm] at hn
    exact Nat.le_of_mul_le_mul_left hn hb
  rw [sub_eq_iff_eq_add.mp hV,theta_add,theta_scale]
  exact dvd_add (theta_dvd (dvd_mul_right _ _)) (dvd_mul_of_dvd_right hj _)

variable {W V l : K[X]} {p r j : ℕ}

/-- Terms of the resonant series beyond the cutoff drive the next variation. -/
theorem Jet.tail (h : Jet m n (d+q) f s) (hv : F-C u*s = X^d*V)
    (hw : theta m n f F = X^d*W) :
    Agree q W (theta m n f V - (n:K[X])*(d:K[X])*f*V) := by
  have he : theta m n f (X^d*V) = X^d*(theta m n f V-(n:K[X])*(d:K[X])*f*V) := by
    have hu : radial (X^d:K[X]) = (d:K[X])*X^d := by
      ext i
      rw [radial_coeff,coeff_natCast_mul,coeff_X_pow]
      split <;> simp_all
    have ht : radial (X^d*V) = (d:K[X])*X^d*V+X^d*radial V := by
      rw [← hu]
      unfold radial
      rw [derivative_mul]; ring
    simp only [theta,ht]
    ring
  rw [sub_eq_iff_eq_add.mp hv,theta_add,theta_scale,he] at hw
  obtain ⟨B,hB⟩ := h.theta_eq
  rw [hB,pow_add] at hw
  refine ⟨C u*B,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero d X_ne_zero)
  linear_combination -hw

def variation (j n d : ℕ) (l V : K[X]) :=
  j*(radial l*V)-n*(l*radial V)-(n:K[X])*(d:K[X])*l*V

/-- Multiply the tangent by a fractional-power jet. The logarithmic derivative
of the jet eliminates division by f, provided p*j = m*r. -/
theorem Jet.weighted_tail (h : Jet p r q f l) (hp : 0 < p) (hj : p*j = m*r)
    (hw : Agree q W (theta m n f V - (n:K[X])*(d:K[X])*f*V)) :
    Agree q (l*W) (f*variation j n d l V) := by
  refine ((Agree.refl _).mul hw).trans ?_
  rw [Agree,← xpow_cancel (show (p:K[X]).eval 0 ≠ 0 by
    rw [eval_natCast]; exact Nat.cast_ne_zero.mpr hp.ne')]
  have hj' : (p:K[X])*j = m*r := by exact_mod_cast hj
  convert dvd_mul_of_dvd_right h.theta_eq ((m:K[X])*V) using 1
  unfold variation theta
  linear_combination -(f*radial l*V)*hj'

end J2.GD
