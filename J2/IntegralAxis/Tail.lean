module

public import J2.IntegralAxis.Root

/-! # The first two terms of a near-cube expansion -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

def initial (k : ℕ) (φ : Polynomial K) := φ %ₘ X^(k+1)

theorem initial_degree (φ : Polynomial K) (k : ℕ) : (initial k φ).natDegree ≤ k := by
  have he := natDegree_modByMonic_lt φ (monic_X_pow (k+1)) (by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at this
    omega)
  rw [natDegree_X_pow] at he
  exact Nat.le_of_lt_succ he

theorem initial_agree (φ : Polynomial K) (k : ℕ) : Agree (k+1) φ (initial k φ) :=
  ⟨φ /ₘ X^(k+1),sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (modByMonic_add_div ..).symm)⟩

theorem remove_factor (hh : X^q ∣ f-g) (hd : f.natDegree ≤ q+n) (hg : g.natDegree ≤ q+n) :
    ∃ R, R.natDegree ≤ n ∧ f = g+X^q*R := by
  obtain ⟨R,hR⟩ := hh
  refine ⟨R,?_,by rw [← hR]; ring⟩
  by_cases hz : R = 0
  · simp [hz]
  have hl := (natDegree_sub_le ..).trans (max_le hd hg)
  rw [hR,natDegree_X_pow_mul _ hz] at hl
  omega

theorem Root.approx (h : Root k f g φ) (hk : 2 ≤ k)
    (hs : ψ.natDegree ≤ k) (ha : Agree (2*k) φ ψ) :
    ∃ (R : Polynomial K) (w : K), R.natDegree ≤ k ∧
      f = ψ^3+X^(2*k)*R ∧ 3*g = 3*ψ^4+4*ψ*X^(2*k)*R+(X^(2*k))^2*C w := by
  have he := (h.cube.lower (by omega : 2*k ≤ 7*k-1)).trans (ha.pow 3)
  obtain ⟨R,hr,hf⟩ := remove_factor (n := k) he
    (by have := h.df; omega) (by rw [natDegree_pow]; omega)
  have hl : X^(4*k) ∣ 3*g-(4*ψ*f-ψ^4) := by
    have hu := ((Agree.refl 3).mul h.fourth).sub
      ((((Agree.refl 4).mul (Agree.refl ψ)).mul h.cube).sub (Agree.refl (ψ^4)))
    apply (hu.lower (by omega : 4*k ≤ 7*k-1)).dvd
    rw [show 3*φ^4-(4*ψ*φ^3-ψ^4) = (φ-ψ)^2*(3*φ^2+2*φ*ψ+ψ^2) by ring,
      show 4*k = 2*k*2 by omega,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 2) _
  have hd : (3*g).natDegree ≤ 4*k+0 := by
    rw [← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans h.dg
  have hd' : (4*ψ*f-ψ^4).natDegree ≤ 4*k+0 := by
    rw [mul_assoc,← map_ofNat C]
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by have := h.df; omega)))
      (by rw [natDegree_pow]; omega))
  obtain ⟨W,hw,hg⟩ := remove_factor hl hd hd'
  refine ⟨R,W.coeff 0,hr,hf,?_⟩
  rw [hg,hf,← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hw),
    show 4*k = 2*k*2 by omega,pow_mul]
  ring

end J2.IntegralAxis
