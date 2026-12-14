module

public import J2.Pivot.Chart
public import J2.GD.NegativeLight

/-! # A negative GD test excludes every split strictly before slope one -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K L : Type*} [Field K] [Field L] {P Q H R U V : Plane K} {z J w α β : K} {f : Polynomial K}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {S : Finset K}

variable {k F c : ℕ}

theorem unit_slope (hp : Starts P k) (hk : 0 < k)
    (he : localJac k F P Q = MvPolynomial.C J*x K^(k+F+c)) (hj : J ≠ 0)
    (ht : GD.negativeTest k c k k = false) :
    Bound (inward 1 1) P (-(k:ℤ)) ∧ Bound (inward 1 1) Q (-(F:ℤ)) := by
  have hw : Bound (inward (1:ℕ) (1:ℕ)) P (-(((1:ℕ):ℤ)*k)) := by
    obtain ⟨a,b,ha,hb,_,hd,hs⟩ := slope hp hk hk
    rcases le_or_gt (b*k) (a*k) with hle|hl
    · exact weaken hd hb (by simpa using Nat.le_of_mul_le_mul_right hle hk)
    obtain ⟨hco,hwide⟩ := hs hl
    have hh : Split P P (front P k a b) 1 1 k a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hp.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨u,hu⟩ := GD.negative_full hh hp hd hk ha hb hco hl
      (he.trans (mul_comm _ _)) (by simp [hj]) hl ht
    have hb₁ := hh.integer hb hco hk hu
    have := Nat.lt_of_mul_lt_mul_right hl
    omega
  refine ⟨by simpa using hw,?_⟩
  by_cases hq : Q = 0
  · simp [hq,Bound]
  obtain ⟨B,g,hg⟩ := layer_exists 1 1 F hq
  by_cases hm : B ≤ 0
  · exact hg.top.bound.mono (by omega)
  have ha : Layer 1 1 k P 0 (col (front P k 1 1)) := by
    have h := layer_of_top (hp.top hw) k
    simpa [front] using h
  have hb := ha.bracket hg
  have hs := (top_C_X_pow (inward 1 1) hj (k+F+c)).bound
  rw [he,hs.face_zero (by rw [inward_zero]; omega),map_zero,mul_zero,Int.cast_zero,
    zero_mul,zero_mul,zero_sub,neg_eq_zero] at hb
  have hd := derivative_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (hg.ne (by decide))))
  rw [hp.front_degree (by decide) (by decide)] at hd
  omega

theorem width32 (hp : (border P).rootMultiplicity z = 32)
    (he : localJac 32 48 P Q = MvPolynomial.C J*x K^81) (hj : J ≠ 0) :
    Bound (inward 1 1) (center z P) (-32) ∧
    Bound (inward 1 1) (center z Q) (-48) := by
  have hn : border P ≠ 0 := by intro hz; rw [hz,rootMultiplicity_zero] at hp; contradiction
  exact unit_slope (c := 1) (F := 48) (row_center_starts hn hp) (by decide)
    (centered_source he z) hj (by decide +kernel)

end J2.SevenOrbit
