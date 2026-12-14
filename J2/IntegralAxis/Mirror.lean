module

public import J2.IntegralAxis.Spin

/-! # Finite orders of the two depressed cubic coefficients -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

theorem mirror_order (ha : A.natDegree+q ≤ n) :
    X^q ∣ reflect n A := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_reflect,revAt_le (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem mirror_nat (n i : ℕ) (A : Polynomial K) :
    reflect n ((i:Polynomial K)*A) = i*reflect n A := by
  rw [← map_natCast C,reflect_C_mul]

theorem mirror_two (ha : A.natDegree ≤ n) (hf : F.natDegree ≤ n) (hh : H.natDegree ≤ n)
    (he : (3*A*H-F^2).natDegree+q ≤ n+n) :
    Agree q (3*reflect n A*reflect n H) (reflect n F^2) := by
  have hl := mirror_order he
  rw [mul_assoc,pow_two,reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 3),
    mirror_nat,reflect_mul _ _ ha hh,reflect_mul _ _ hf hf,Nat.cast_ofNat,
    ← mul_assoc,← pow_two] at hl
  exact hl

theorem mirror_three (ha : A.natDegree ≤ n) (hf : F.natDegree ≤ n) (hh : H.natDegree ≤ n)
    (hm : M.natDegree ≤ n) (he : (27*A^2*M-9*A*F*H+2*F^3).natDegree+q ≤ n+n+n) :
    Agree q (27*(reflect n A)^2*reflect n M-9*reflect n A*reflect n F*reflect n H+
      2*(reflect n F)^3) 0 := by
  have hl := mirror_order he
  rw [show 27*A^2*M-9*A*F*H+2*F^3 = 27*(A*A*M)-9*(A*F*H)+2*(F*F*F) by ring,
    reflect_add,reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 27),
    ← Nat.cast_ofNat (R := Polynomial K) (n := 9),← Nat.cast_ofNat (R := Polynomial K) (n := 2),
    mirror_nat,mirror_nat,mirror_nat,reflect_mul _ _ (natDegree_mul_le.trans (add_le_add ha ha)) hm,
    reflect_mul _ _ (natDegree_mul_le.trans (add_le_add ha hf)) hh,
    reflect_mul _ _ (natDegree_mul_le.trans (add_le_add hf hf)) hf,
    reflect_mul _ _ ha ha,reflect_mul _ _ ha hf,reflect_mul _ _ hf hf] at hl
  unfold Agree
  rw [sub_zero]
  push_cast at hl
  convert hl using 1
  ring

theorem mirror_triple (hk : 0 < k) (s u : K)
    (ha : A.natDegree ≤ 3*k) (hh : H.natDegree ≤ 3*k) (M : Polynomial K) :
    reflect (3*k) (triple k 1 s u (flow k 3 s u A) H M) =
      3*reflect (3*k) M-3*spin (3*k) (2*k) s u (reflect (3*k) H)+
      spin (3*k) (2*k) s u (spin (3*k) k s u (spin (3*k) 0 s u (reflect (3*k) A))) := by
  have hn : 0 < 3*k := by omega
  rw [triple,reflect_add,reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 3),
    mirror_nat,mirror_nat,Nat.cast_ofNat,mirror_flow hh hn (show 3*k = 1*k+2*k by omega),
    mirror_flow ((flow_le ..).trans ((flow_le ..).trans ha)) hn (show 3*k = 1*k+2*k by omega),
    mirror_flow ((flow_le ..).trans ha) hn (show 3*k = (1+1)*k+k by omega),
    mirror_flow ha hn (show 3*k = 3*k+0 by omega)]

end J2.IntegralAxis
