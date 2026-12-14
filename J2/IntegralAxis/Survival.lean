module

public import J2.IntegralAxis.Root
public import J2.Good.Specialize
public import J2.TwoRoots.Variation

/-! # Survival of a centered cubic and quartic angle under reduction -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD Good

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial
open TwoRoots (coeff_one_mul)

theorem zero_linear_power (hf : f.coeff 1 = 0) (n : ℕ) : (f^n).coeff 1 = 0 := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih => rw [pow_succ,coeff_one_mul,hf,ih]; ring

theorem Root.f1 (h : Root k f g φ) (hk : 0 < k) : f.coeff 1 = 0 := by
  rw [h.cube.coeff (by omega : 1 < 7*k-1),zero_linear_power h.center]

theorem Root.g1 (h : Root k f g φ) (hk : 0 < k) : g.coeff 1 = 0 := by
  rw [h.fourth.coeff (by omega : 1 < 7*k-1),zero_linear_power h.center]

variable [CharP K p]

theorem balance_linear (h : Balance 4 3 q f g e) (hp : q+1 < p)
    (hf : f.coeff 1 = 0) (hg : g.coeff 1 = 0) : e.coeff 1 = 0 := by
  have ht := congrArg (fun A : Polynomial K => A.coeff 1) h.second
  rw [coeff_sub,bracket_eq,theta_coeff,coeff_natCast_mul,coeff_natCast_mul,
    zero_linear_power hf,coeff_one_mul,coeff_one_mul,coeff_one_mul,
    radial_coeff,radial_coeff,radial_coeff,radial_coeff,hg,h.g0] at ht
  apply mul_left_cancel₀ (natCast_nonzero (K := K) (p := p) (Nat.succ_pos _) hp)
  rw [Nat.cast_succ]
  push_cast at ht
  linear_combination ht

variable [IsAlgClosed K]

/-- Centering rules out the single linear factor left by a degree sum of q+1. -/
theorem centered_rigid (hk : 0 < k) (hp : 12*k < p) (h : Balance 4 3 (7*k-1) f g e)
    (hf : f.natDegree ≤ 3*k) (hg : g.natDegree ≤ 4*k)
    (hd : 7*k-1+e.natDegree ≤ 12*k)
    (hf' : f.coeff 1 = 0) (hg' : g.coeff 1 = 0)
    (gap : X^(7*k-1) ∣ bracket 4 3 f g) (he : f^4 = g^3) :
    f = 1 ∧ g = 1 ∧ e = 1 := by
  by_cases hs : f.natDegree+g.natDegree < 7*k-1
  · exact h.rigid (p := p) (by decide) (by omega) (by omega) (by omega) gap hs
  have hh := congrArg natDegree he
  rw [natDegree_pow,natDegree_pow] at hh
  have hn := ne_zero h.f0
  have ht := mul_ne_zero (ne_zero h.g0) (ne_zero h.l0)
  have ho {r : K} (hr : 0 < f.rootMultiplicity r) :
      3*f.rootMultiplicity r < (g*e).rootMultiplicity r := by
    rw [rootMultiplicity_mul ht]
    exact h.orders (p := p) (by decide) (by omega) (by omega) he hr
  obtain ⟨z,_,hz⟩ := get_root h.f0 (by intro h₀; rw [h₀,natDegree_one] at hs; omega)
  have hh' : f^3 ∣ g*e := by
    apply GD.dvd_of_orders (pow_ne_zero _ hn)
    intro x
    rw [order_pow hn]
    by_cases hx : 0 < f.rootMultiplicity x
    · exact (ho hx).le
    rw [Nat.eq_zero_of_not_pos hx,mul_zero]
    exact Nat.zero_le _
  obtain ⟨T,hT⟩ := hh'
  have hn' : T ≠ 0 := by intro h₀; rw [hT,h₀,mul_zero] at ht; contradiction
  have hv := congrArg natDegree hT
  rw [natDegree_mul (ne_zero h.g0) (ne_zero h.l0),natDegree_mul (pow_ne_zero _ hn) hn',
    natDegree_pow] at hv
  have h₁ := congrArg (fun A : Polynomial K => A.coeff 1) hT
  have hz' : (f^3).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h.f0,one_pow]
  rw [coeff_one_mul,coeff_one_mul,hg',zero_linear_power hf',hz',
    balance_linear (p := p) h (by omega) hf' hg'] at h₁
  have hy : T.coeff 1 = 0 := by simpa using h₁.symm
  have hx := ho hz
  rw [hT,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hn) hn'),order_pow hn] at hx
  have hl : T.natDegree < 1 := GD.degree_drop (by omega) hy (by omega)
  have hl' := natDegree_le_of_dvd ((le_rootMultiplicity_iff (a := z) hn').mp le_rfl) hn'
  rw [natDegree_pow,natDegree_X_sub_C] at hl'
  omega

end J2.IntegralAxis
