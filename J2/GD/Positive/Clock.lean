module

public import J2.GD.Positive.Power
public import J2.GD.Radical

/-! # Positive clock as a one-parameter equation (240) -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {f g S : Polynomial K} {m n D : ℕ} {a b c : K}

def Centered (f : Polynomial K) : Prop := f.coeff (f.natDegree-1) = 0

def defect (f : Polynomial K) := X*(radial f-(f.natDegree:Polynomial K)*f)

theorem defect_low (hc : Centered f) (hd : 0 < f.natDegree) :
    (defect f).natDegree < f.natDegree := by
  by_contra! hn
  have h₀ := leadingCoeff_ne_zero.mpr
    (show defect f ≠ 0 from fun h => by rw [h,natDegree_zero] at hn; omega)
  apply h₀
  rw [← coeff_natDegree]
  generalize he : (defect f).natDegree = i at *
  cases i with
  | zero => omega
  | succ i =>
    rw [defect,coeff_X_mul,coeff_sub,radial_coeff,coeff_natCast_mul]
    rcases lt_trichotomy i f.natDegree with h|h|h
    · rw [show i = f.natDegree-1 by omega,hc,mul_zero,mul_zero,sub_zero]
    · rw [h,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt h,mul_zero,mul_zero,sub_zero]

theorem theta_linear (ha : a*((m:K)*f.natDegree-n) = c) :
    theta m n f (C a*X) = X*(C c*f)+C (a*m)*defect f := by
  rw [theta_scale,theta_eq,derivative_X,defect,radial,← ha]
  simp only [map_mul,map_sub,map_natCast]
  ring

theorem clock_equation (hm : 0 < m) (hn : 0 < n) (hf : f ≠ 0) (hc : c ≠ 0) :
    Clock m n f S c ↔ theta m n f S = X*(C c*f) := by
  rw [theta_eq]
  exact ⟨fun h => by rw [h.eqn],fun h => ⟨hm,hn,hf,hc,mul_left_cancel₀ X_ne_zero h⟩⟩

theorem theta_combination (g : Polynomial K) (b : K) (ha : a*((m:K)*f.natDegree-n) = c) :
    theta m n f (C a*X+C b*g) - X*(C c*f) =
      C b*theta m n f g+C (a*m)*defect f := by
  rw [theta_add,theta_linear ha,theta_scale]
  ring

theorem Part.low_combination (h : Part m n D f g) (hz : Centered f)
    (a b : K) :
    (C b*theta m n f g+C (a*m)*defect f).natDegree < f.natDegree := by
  have hd := (Nat.zero_le _).trans_lt h.low
  exact (natDegree_add_le _ _).trans_lt (max_lt
    ((natDegree_C_mul_le _ _).trans_lt h.low)
    ((natDegree_C_mul_le _ _).trans_lt (defect_low hz hd)))

variable [CharZero K]

theorem no_unit_degree (h : Clock m n f S c) (hd : 0 < f.natDegree) :
    m*f.natDegree ≠ n := by
  intro he
  have hl : S.natDegree ≤ 1 := by
    by_contra! ht
    have hh := h.degree hd ht
    have := Nat.mul_lt_mul_of_pos_left ht h.den
    rw [mul_one] at this
    omega
  have ht : (theta m n f S).natDegree < f.natDegree+1 := by
    rcases hl.eq_or_lt with h₁|h₁
    · have hh := theta_drop (m := m) (n := n) (g := S) (by rw [h₁,mul_one,he]) hd
      rwa [h₁] at hh
    exact (theta_le _ _ _ _).trans_lt (by omega)
  rw [(clock_equation h.pos h.den h.nz h.source).mp h,
    natDegree_X_mul (mul_ne_zero (C_ne_zero.mpr h.source) h.nz),natDegree_C_mul h.source] at ht
  exact lt_irrefl _ ht

theorem Part.scalar (h : Part m n D f g) (hD : 1 < D) (hc : c ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ a*((m:K)*f.natDegree-n) = c := by
  have he : n < m*f.natDegree := by
    rw [h.ratio]; simpa using Nat.mul_lt_mul_of_pos_left hD h.den
  have hn : (m:K)*f.natDegree-n ≠ 0 := by
    rw [← Nat.cast_mul]; exact sub_ne_zero.mpr (by exact_mod_cast he.ne')
  exact ⟨_,div_ne_zero hc hn,div_mul_cancel₀ _ hn⟩

theorem Part.form (h : Part m n D f g) (hz : Centered f) (he : Clock m n f S c)
    (ha : a*((m:K)*f.natDegree-n) = c) :
    ∃ b : K, S = C a*X+C b*g := by
  let b := (S-C a*X).coeff D
  have hd := (Nat.zero_le _).trans_lt h.low
  have hh : (theta m n f (S-C a*X)).natDegree < f.natDegree := by
    rw [theta_sub,(clock_equation he.pos he.den he.nz he.source).mp he,theta_linear ha,
      sub_add_cancel_left,natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans_lt (defect_low hz hd)
  have hl : (theta m n f (C b*g)).natDegree < f.natDegree := by
    rw [theta_scale]
    exact (natDegree_C_mul_le _ _).trans_lt h.low
  have heq : (S-C a*X).coeff D = (C b*g).coeff D := by
    have ht := h.monic.coeff_natDegree
    rw [h.degree] at ht
    rw [coeff_C_mul,ht,mul_one]
  exact ⟨b,by linear_combination theta_unique h.den h.ratio hh hl heq⟩

theorem Part.criterion (h : Part m n D f g) (hz : Centered f)
    (hm : 0 < m) (hc : c ≠ 0) (ha : a*((m:K)*f.natDegree-n) = c) :
    (∃ S, Clock m n f S c) ↔
      ∃ b : K, C b*theta m n f g = -(C (a*m)*defect f) := by
  have hf : f ≠ 0 := by
    have := h.low; intro h₀; rw [h₀,natDegree_zero] at this; omega
  constructor
  · rintro ⟨S,he⟩
    obtain ⟨b,rfl⟩ := h.form hz he ha
    have hh := (clock_equation hm h.den hf hc).mp he
    exact ⟨b,by linear_combination hh - theta_combination g b ha⟩
  · rintro ⟨b,hb⟩
    exact ⟨C a*X+C b*g,(clock_equation hm h.den hf hc).mpr
      (by linear_combination theta_combination g b ha + hb)⟩

end J2.GD
