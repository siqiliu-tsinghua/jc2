module

public import J2.IntegralAxis.Mirror

/-! # Cubic root identities for the reversed infinitesimal action -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

theorem cancel_jet (hf : f.eval 0 ≠ 0) (h : Agree q (f*g) (f*e)) : Agree q g e := by
  unfold Agree at h ⊢
  rw [← mul_sub] at h
  exact (xpow_cancel hf).mp h

theorem gain_jet (hf : f.coeff 0 = 0) (h : Agree q g e) : Agree (q+1) (f*g) (f*e) := by
  have hd : X ∣ f := by
    rw [← pow_one X]
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [show i = 0 by omega,hf]
  unfold Agree
  rw [← mul_sub,pow_succ']
  exact mul_dvd_mul hd h

theorem first_spin (k : ℕ) (s u : K) (φ : Polynomial K) :
    spin (3*k) 0 s u (φ^3) = 3*φ^2*spin k 0 s u φ := by
  rw [pow_succ,pow_two,show 3*k = k+k+k by omega,
    spin_mul (k+k) k 0 0,spin_mul k k 0 0]
  ring1

theorem second_spin (k : ℕ) (s u : K) (φ U : Polynomial K) :
    spin (3*k) k s u (3*φ^2*U) =
      6*φ*spin k 0 s u φ*U+3*φ^2*spin k k s u U := by
  have hl := spin_mul (k+k) k 0 k s u (φ*φ) U
  rw [zero_add,spin_mul k k 0 0] at hl
  rw [mul_assoc,← Nat.cast_ofNat (R := Polynomial K) (n := 3),spin_nat,Nat.cast_ofNat,
    pow_two,show 3*k = k+k+k by omega,hl]
  ring1

theorem third_spin (k : ℕ) (s u : K) (φ : Polynomial K) :
    let U := spin k 0 s u φ
    let V := spin k k s u U
    3*U^3-3*spin (3*k) (2*k) s u (3*φ*U^2)+
      spin (3*k) (2*k) s u (spin (3*k) k s u (spin (3*k) 0 s u (φ^3))) =
      3*φ^2*spin k (2*k) s u V := by
  intro U V
  rw [first_spin,second_spin]
  change 3*U^3-3*spin (3*k) (2*k) s u (3*φ*U^2)+
      spin (3*k) (2*k) s u (6*φ*U*U+3*φ^2*V) = _
  rw [show 6*φ*U*U+3*φ^2*V = 6*(φ*U^2)+3*(φ^2*V) by ring, mul_assoc 3 φ,
    spin_add,← Nat.cast_ofNat (R := Polynomial K) (n := 3),
    ← Nat.cast_ofNat (R := Polynomial K) (n := 6),spin_nat,spin_nat,spin_nat]
  have h₁ : spin (3*k) (2*k) s u (φ*U^2) = U*U^2+2*φ*V*U := by
    rw [show 3*k = k+(k+k) by omega,show 2*k = 0+(k+k) by omega,
      spin_mul k (k+k) 0 (k+k),pow_two,spin_mul k k k k]
    change U*(U*U)+φ*(V*U+U*V) = _
    ring1
  have h₂ : spin (3*k) (2*k) s u (φ^2*V) = 2*φ*U*V+φ^2*spin k (2*k) s u V := by
    rw [show 3*k = k+k+k by omega,show 2*k = 0+(2*k) by omega,
      spin_mul (k+k) k 0 (2*k),pow_two,spin_mul k k 0 0]
    change (U*φ+φ*U)*V+φ*φ*spin k (2*k) s u V = _
    rw [Nat.zero_add]
    ring1
  rw [h₁,h₂]
  push_cast
  ring1

variable [CharZero K]

theorem root_jet (hφ : φ.eval 0 = 1) (hf : Agree (q+1) f (φ^3))
    (hF : Agree (q+1) F (3*φ^2*U)) (hz : F.coeff 0 = 0)
    (h₂ : Agree q (3*f*H) (F^2))
    (h₃ : Agree (q+1) (27*f^2*M-9*f*F*H+2*F^3) 0) :
    Agree q H (3*φ*U^2) ∧ Agree (q+1) M (U^3) := by
  have hh : Agree q H (3*φ*U^2) := by
    apply cancel_jet (f := 3*φ^3) (by simp [hφ])
    have hp := (((Agree.refl 3).mul (hf.lower (Nat.le_succ q))).mul (Agree.refl H)).symm.trans
      (h₂.trans ((hF.lower (Nat.le_succ q)).pow 2))
    convert hp using 1
    ring1
  refine ⟨hh,?_⟩
  have hu := (gain_jet hz hh).trans (hF.mul (Agree.refl _))
  have he := ((((Agree.refl 27).mul (hf.pow 2)).mul (Agree.refl M)).sub
    (((Agree.refl 9).mul hf).mul hu)).add ((Agree.refl 2).mul (hF.pow 3))
  rw [← mul_assoc] at he
  have hl := he.symm.trans h₃
  apply cancel_jet (f := 27*φ^6) (by simp [hφ])
  unfold Agree at hl ⊢
  convert hl using 1
  ring1

def cubeFlow (k : ℕ) (s u : K) (φ : Polynomial K) :=
  spin k (2*k) s u (spin k k s u (spin k 0 s u φ))

theorem Layout.cube (h : Layout k s u j v w a b c d A B H M)
    (hφ : φ.eval 0 = 1) (he : Agree (2*k+1) (reflect (3*k) A) (φ^3)) :
    Agree (2*k+1) (reflect (3*k) (triple k 1 s u (flow k 3 s u A) H M))
      (3*φ^2*cubeFlow k s u φ) := by
  have hk := h.hk
  have hf := ((flow_le k 3 s u A).trans h.degA.le)
  have h₂ := mirror_two h.degA.le hf h.degH.le
    (q := 2*k) (by have := h.second; omega)
  have h₃ := mirror_three h.degA.le hf h.degH.le h.degM.le
    (q := 2*k+1) (by have := h.third; omega)
  rw [mirror_flow h.degA.le (by omega) (show 3*k = 3*k+0 by omega)] at h₂ h₃
  have hF := spin_congr he (3*k) 0 s u
  have hF' := hF
  rw [first_spin] at hF'
  obtain ⟨hh,hm⟩ := root_jet hφ he hF' (by simp) h₂ h₃
  rw [mirror_triple hk _ _ h.degA.le h.degH.le,cubeFlow,← third_spin]
  exact (((Agree.refl 3).mul hm).sub ((Agree.refl 3).mul (spin_lift hh _ _ _))).add
    (spin_congr (spin_congr hF _ _ _ _) _ _ _ _)

end J2.IntegralAxis
