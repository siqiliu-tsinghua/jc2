module

public import J2.TwoHundred.Seven.Model
public import J2.GD.Jet.Shifted

/-! # Solving the first angular variation and eliminating its resonant term -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {f g p q t u : Polynomial K} {d c b κ r l : K}
  {n m : ℕ}

def det (f g p q : Polynomial K) := 3*f*q-4*p*g

theorem parameter (h : 3*f*derivative g-4*derivative f*g = C κ*X^15)
    (p q : Polynomial K) (hm : m+n = 7) :
    GD.shifted m 3 (2*n) f (det f g p q) =
      (m:Polynomial K)*C κ*X^16*p - 3*f*linear n f g p q := by
  have hmn : (m:Polynomial K)+n = 7 := by rw [← Nat.cast_add,hm]; norm_num
  rw [GD.shifted,GD.theta_eq]
  unfold det linear
  simp only [derivative_mul,derivative_ofNat,derivative_sub]
  push_cast
  linear_combination (m:Polynomial K)*X*p*h - 3*X*f*(p*derivative g-derivative f*q)*hmn

theorem det_bound {a b : ℕ} (hf : f.natDegree ≤ 7) (hg : g.natDegree ≤ 9)
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (det f g p q).natDegree ≤ max (7+b) (a+9) := by
  unfold det
  rw [mul_assoc,mul_assoc (4:Polynomial K),← map_ofNat (C : K →+* Polynomial K),
    ← map_ofNat (C : K →+* Polynomial K) 4]
  apply (natDegree_sub_le ..).trans
  exact max_le_max ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add hf hq)))
    ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add hp hg)))

structure First (f g p q : Polynomial K) (r l : K) : Prop where
  left : p = C r*(X*derivative f-7*f)
  right : 3*q = C r*(3*X*derivative g-28*g)+C l*X^2*f

variable [CharZero K]

theorem Model.variation (h : Model f g p q t u d c b κ) :
    ∃ r l : K, First f g p q r l := by
  have he := parameter h.corner p q (show 6+1 = 7 by rfl)
  rw [h.first,mul_zero,sub_zero] at he
  have hd : X^16 ∣ GD.shifted (2*3) 3 2 f (det f g p q) := by
    rw [show GD.shifted (2*3) 3 2 f (det f g p q) = _ from he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨a,l,hl⟩ := GD.shifted_integral (by decide) h.f0 hd
    (by rw [h.df]) (det_bound h.df.le h.dg.le h.dp h.dq)
  let r := a/κ
  have hr : C a = C r*C κ := by rw [← map_mul,div_mul_cancel₀ _ h.kn]
  rw [hr] at hl
  have hp : p = C r*(X*derivative f-7*f) := by
    rw [hl,GD.shifted,GD.theta_eq] at he
    simp only [derivative_add,derivative_mul,derivative_C,derivative_pow,
      derivative_X] at he
    norm_num [map_ofNat] at he
    apply mul_left_cancel₀ (show 6*C κ*X^16 ≠ (0:Polynomial K) from
      mul_ne_zero (mul_ne_zero (by norm_num) (C_ne_zero.mpr h.kn)) (pow_ne_zero _ X_ne_zero))
    linear_combination -he
  refine ⟨r,l,hp,?_⟩
  have hf : f ≠ 0 := by intro hz; have := h.df; simp [hz] at this
  apply mul_left_cancel₀ hf
  rw [det,hp] at hl
  linear_combination hl-C r*X*h.corner

omit [CharZero K] in
theorem First.coefficient (h : First f g p q r l) (i : ℕ) :
    p.coeff i = r*(i-7:K)*f.coeff i := by
  rw [h.left,coeff_C_mul,coeff_sub,show X*derivative f = GD.radial f from rfl,GD.radial_coeff,
    ← map_ofNat (C : K →+* Polynomial K) 7,coeff_C_mul]
  ring

theorem Model.constants (h : Model f g p q t u d c b κ) (hs : First f g p q r l) :
    7*r = -6*d ∧ 21*b*f.coeff 0 = d*f.coeff 1 ∧ d ≠ 0 ∧ f.coeff 1 ≠ 0 := by
  have hp := hs.coefficient 0
  have hq := hs.coefficient 1
  rw [h.test.p0,Nat.cast_zero] at hp
  rw [h.test.first,Nat.cast_one] at hq
  have hr : 7*r = -6*d := by
    apply mul_right_cancel₀ h.f0
    linear_combination hp
  have he : 21*b*f.coeff 0 = d*f.coeff 1 := by
    linear_combination 7*hq-6*f.coeff 1*hr
  have hn := mul_ne_zero (mul_ne_zero (show (21:K) ≠ 0 by norm_num) h.bn) h.f0
  exact ⟨hr,he,mul_ne_zero_iff.mp (he ▸ hn)⟩

end J2.TwoHundred.Seven
