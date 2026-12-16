module

public import J2.SevenTen.Simple

/-! # Cancellation of the source corrections and the remaining free direction -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}
variable {ξ η δ τ a₀ a₁ a₂ b₀ b₁ b₂ : K[X]} {l μ : K}

def obstruction (k ξ η : K[X]) :=
  k.coeff 2*((k*η).coeff 35+(ξ^2).coeff 35) - 2*ξ.coeff 18*(k*ξ).coeff 19

variable [CharZero K]

theorem Expansion.necessary
    (h : Expansion f g e b d w k ξ η (C l*X^17) (C μ*X^34))
    (s : Ratios f g e b d w a₀ a₁ a₂ b₀ b₁ b₂) (ht : Either a₀ a₁ a₂ b₀ b₁ b₂)
    (hk : (k^2).coeff 3 ≠ 0) :
    η.coeff 33 = 0 ∧ (ξ.coeff 18 = 0 ∨ obstruction k ξ η = 0) := by
  have he := (h.ratio0 s).coeff (by decide : 3 < 5)
  rcases ht with h₀|⟨h₂,ht⟩
  · exact (hk (he.symm.trans h₀)).elim
  have hx := (h.simple2 s (dvd_mul_left ..)).coeff (by decide : 33 < 34)
  rw [coeff_ofNat_mul,h₂,mul_zero] at hx
  refine ⟨hx.symm,?_⟩
  have h₁ := (h.simple1 s).coeff (by decide : 18 < 19)
  rw [coeff_add,coeff_ofNat_mul,coeff_C_mul_X_pow,ite_eq_right (by decide),mul_zero,add_zero] at h₁
  rcases ht with hz|hz
  · exact Or.inl (h₁.symm.trans hz)
  right
  rw [(h.simple0 s).coeff (by decide : 2 < 3),h₁] at hz
  have hb := (h.ratio1 s).coeff (by decide : 19 < 20)
  rw [mul_assoc,mul_assoc (C l),coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul k 17 2] at hb
  have hc := (h.ratio2 s).coeff (by decide : 35 < 36)
  rw [mul_assoc (2:K[X]) k,mul_assoc (2:K[X]) (C l*X^17),mul_assoc (C l),coeff_ofNat_mul,
    coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by decide),add_zero,
    coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul ξ 17 18] at hc
  rw [hb] at hz
  unfold obstruction
  linear_combination hz - k.coeff 2*hc/2

omit [CharZero K] in
theorem direction_two (k : K[X]) : (direction k).coeff 2 = -42*k.coeff 2 := by
  rw [direction,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,GD.radial_coeff]
  norm_num
  ring

omit [CharZero K] in
theorem direction_four (k : K[X]) : (k*direction k).coeff 4 = -42*(k^2).coeff 4 := by
  have he : k*direction k = 98*k^2-35*GD.radial (k^2) := by
    rw [direction,GD.radial,GD.radial,derivative_pow,C_eq_natCast]
    norm_num
    ring
  rw [he,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,GD.radial_coeff]
  norm_num
  ring

omit [CharZero K] in
theorem eliminate (hu : ξ = C a*Formal.first k)
    (hv : Agree 36 η (C (11*a^2)*Formal.second f k+C r*X^31*direction k)) :
    obstruction k ξ η = a^2*Formal.obstruction f k+(k^2).coeff 4*η.coeff 33 := by
  have he := hv.coeff (by decide : 33 < 36)
  rw [coeff_add,mul_assoc (C r),coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul (direction k) 31 2,direction_two] at he
  have hd := (left k hv).coeff (by decide : 35 < 36)
  rw [mul_add,mul_left_comm k (C _),show k*(C r*X^31*direction k) =
    C r*(X^31*(k*direction k)) by ring,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul (k*direction k) 31 4,direction_four] at hd
  rw [obstruction,Formal.obstruction,hd,he,hu,mul_pow,← map_pow,coeff_C_mul,coeff_C_mul,
    mul_left_comm k (C _),coeff_C_mul]
  ring

theorem Expansion.active (h : Expansion f g e b d w k ξ η δ τ)
    (hd : d.coeff 31 ≠ 0) (hk : k.coeff 2 ≠ 0) (hu : ξ = C a*Formal.first k)
    (hv : Agree 36 η (C (11*a^2)*Formal.second f k+C r*X^31*direction k))
    (hz : η.coeff 33 = 0) : a ≠ 0 := by
  intro ha
  have he := hv.coeff (by decide : 33 < 36)
  rw [hz,ha,coeff_add,mul_assoc (C r),coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul (direction k) 31 2,direction_two] at he
  have hr : r = 0 := by
    simpa [hk] using he.symm
  have hv' := hv.coeff (by decide : 31 < 36)
  simp [ha,hr] at hv'
  have h₁ := h.second.coeff (by decide : 31 < 36)
  rw [hu,ha,map_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h₁
  have hh : X^32 ∣ η := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases hi' : i = 31
    · rwa [hi']
    exact X_pow_dvd_iff.mp h.vη _ (by omega)
  rw [coeff_ofNat_mul,X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hh (5*k^4)) 31 (by decide)] at h₁
  exact (mul_ne_zero (by norm_num : (2:K) ≠ 0) hd) h₁

end J2.SevenTen.Grid
