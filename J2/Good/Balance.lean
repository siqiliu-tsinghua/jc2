module

public import J2.GD.Jet.Shifted
public import J2.Good.Orders

/-! # An auxiliary polynomial for reducing a monomial Euler equation

Keep the normalized difference of the two powers after removing the prescribed
zero at the origin. Its differentiated equation remains useful even when
the leading coefficient of the original Euler equation vanishes. -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {m n q : ℕ}

section
variable {R S : Type*} [CommRing R] [CommRing S] {u v w : Polynomial R}

def bracket (m n : ℕ) (f g : Polynomial R) :=
  (m:Polynomial R)*(X*derivative f*g)-(n:Polynomial R)*(f*(X*derivative g))

structure Balance (m n q : ℕ) (f g l : Polynomial R) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  l0 : l.coeff 0 = 1
  first : (q:Polynomial R)*(f^m-g^n) = bracket m n f g*l
  second : (q:Polynomial R)*(g*l)-bracket n 1 g l = (q:Polynomial R)*f^(m-1)

theorem bracket_map (m n : ℕ) (u v : Polynomial R) (φ : R →+* S) :
    bracket m n (u.map φ) (v.map φ) = (bracket m n u v).map φ := by
  simp only [bracket,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_natCast,
    map_X,derivative_map]

theorem Balance.map (h : Balance m n q u v w) (φ : R →+* S) :
    Balance m n q (u.map φ) (v.map φ) (w.map φ) := by
  refine ⟨by simp [h.f0],by simp [h.g0],by simp [h.l0],?_,?_⟩
  · simpa only [bracket_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_natCast] using congrArg (Polynomial.map φ) h.first
  · simpa only [bracket_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_natCast] using congrArg (Polynomial.map φ) h.second

theorem Balance.of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : Balance m n q (u.map φ) (v.map φ) (w.map φ)) : Balance m n q u v w := by
  refine ⟨hi (by simpa using h.f0),hi (by simpa using h.g0),hi (by simpa using h.l0),
    Polynomial.map_injective φ hi ?_,Polynomial.map_injective φ hi ?_⟩
  · simpa only [bracket_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_natCast] using h.first
  · simpa only [bracket_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_natCast] using h.second

end

variable {K : Type*} [Field K] {f g l : Polynomial K} {c : K}

theorem bracket_dilate (m n : ℕ) (f g : Polynomial K) (a : K) :
    bracket m n (dilate a f) (dilate a g) = dilate a (bracket m n f g) := by
  simp only [bracket,map_sub,map_mul,map_natCast,dilate_X,derivative_dilate]
  ring

theorem Balance.dilation (h : Balance m n q f g l) (a : K) :
    Balance m n q (dilate a f) (dilate a g) (dilate a l) := by
  refine ⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],
    by simp [coeff_dilate,h.l0],?_,?_⟩
  · simpa only [bracket_dilate,map_mul,map_pow,map_sub,map_natCast] using
      congrArg (dilate a) h.first
  · simpa only [bracket_dilate,map_mul,map_pow,map_sub,map_natCast] using
      congrArg (dilate a) h.second

theorem bracket_eq (m n : ℕ) (f g : Polynomial K) : bracket m n f g = GD.theta m n f g :=
  rfl

theorem balance_second (hm : 0 < m) (hc : c ≠ 0)
    (he : GD.theta m n f g = C c*X^q)
    (hl : (q:Polynomial K)*(f^m-g^n) = C c*(X^q*l)) :
    (q:Polynomial K)*(g*l)-bracket n 1 g l = (q:Polynomial K)*f^(m-1) := by
  have hp := GD.theta_power g f n hm
  have ha : GD.theta n m g f = -(C c*X^q) := by
    rw [← he,GD.theta,GD.theta]
    ring
  rw [ha] at hp
  have hh := congrArg (GD.theta n 1 g) hl
  rw [← C_eq_natCast,GD.theta_scale,GD.theta_scale,hp,C_eq_natCast] at hh
  have hs := GD.shifted_factor n 1 q g l
  rw [GD.shifted,one_mul] at hs
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero q X_ne_zero))
  rw [bracket_eq]
  linear_combination hh+C c*hs

theorem balance [CharZero K] (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (hc : c ≠ 0)
    (he : GD.theta m n f g = C c*X^q) :
    ∃ l, Balance m n q f g l ∧
      q+l.natDegree ≤ max (m*f.natDegree) (n*g.natDegree) := by
  have hj : GD.Jet m n q f g :=
    (GD.jet_iff hn (by rw [← coeff_zero_eq_eval_zero,hf])
      (by rw [← coeff_zero_eq_eval_zero,hg])).mpr (he ▸ dvd_mul_left _ _)
  let b := C ((q:K)/c)*(f^m-g^n)
  have hb : (q:Polynomial K)*(f^m-g^n) = C c*b := by
    unfold b
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hc,C_eq_natCast]
  have hd : X^q ∣ b := dvd_mul_of_dvd_right (by
    simpa only [neg_sub] using dvd_neg.mpr hj.agree) _
  obtain ⟨l,hl⟩ := hd
  rw [hl] at hb
  have hs := balance_second hm hc he hb
  have h0 := congrArg (eval 0) hs
  simp only [bracket,eval_mul,eval_natCast,eval_X,eval_sub,eval_pow,
    ← coeff_zero_eq_eval_zero,hf,hg,zero_mul,mul_zero,sub_zero,
    one_pow,one_mul,mul_one] at h0
  have hl0 : l.coeff 0 = 1 := (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'))
    (by rw [mul_one]; exact h0)
  have hh : b.natDegree ≤ max (m*f.natDegree) (n*g.natDegree) := by
    refine (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans ?_)
    rw [natDegree_pow,natDegree_pow]
  rw [hl,natDegree_X_pow_mul _ (ne_zero hl0),add_comm] at hh
  exact ⟨l,⟨hf,hg,hl0,by rw [bracket_eq,he,mul_assoc,hb],hs⟩,hh⟩

end J2.Good
