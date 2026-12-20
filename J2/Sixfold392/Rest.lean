module

public import J2.Sixfold392.Balance
public import J2.Approx.Nonzero
public import J2.Local.Corrections

/-! # Removing the first two powers from the second polynomial -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

theorem Band.mul (p : Band P e d a b c) (q : Band Q k d a b c) :
    Band (P*Q) (e+k) d a b c := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [map_mul]
    exact (p.left.mul q.left).mono (by omega)
  · rw [stem,map_mul,map_mul]
    exact (p.right.mul q.right).mono (by omega)
  · exact (p.high.mul q.high).mono (by omega)

theorem band_four : Band (x K^4) 1 d a b c := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [south,map_pow,subst_x]
    exact ((bound_x _ _).pow 4).mono (by decide)
  · simp only [stem,bend,center,map_pow,subst_x]
    exact ((bound_x _ _).pow 4).mono (by decide)
  · exact ((bound_x _ _).pow 4).mono (by decide)

def rest (P Q V : Plane K) (z : K) :=
  C (6:K)*(Q-V^7-C z*(x K^4*P))-C (7:K)*(V*(P-V^6))

theorem jac_rest (P Q V : Plane K) (z : K) :
    localJac 24 28 P (rest P Q V z) + 7*(P-V^6)*localJac 24 4 (P-V^6) V =
      6*localJac 24 28 P Q := by
  have hs : localJac 24 24 P P = 0 := by unfold localJac; ring
  have hs' : localJac 4 4 V V = 0 := by unfold localJac; ring
  have hv : localJac 24 4 (P-V^6) V = localJac 24 4 P V := by
    erw [localJac_swap,localJac_sub,localJac_pow 4 4 V V 6,hs',mul_zero,sub_zero,localJac_swap]
    ring
  have hd : localJac 24 28 P (x K^4*P) = x K^4*localJac 24 24 P P :=
    localJac_pad (by decide : (24:ℤ) ≤ 28) 24 P P
  have hm : localJac 24 28 P (V*(P-V^6)) = localJac 24 4 P V*(P-V^6)+
      V*localJac 24 24 P (P-V^6) := localJac_mul 24 4 24 _ _ _
  have h7 : localJac 24 28 P (V^7) = 7*V^6*localJac 24 4 P V := by
    exact localJac_pow 24 4 P V 7
  have h6 : localJac 24 24 P (V^6) = 6*V^5*localJac 24 4 P V := by
    simpa using localJac_pow 24 4 P V 6
  rw [rest,localJac_sub,localJac_C_mul,localJac_C_mul,localJac_sub,localJac_sub,
    localJac_C_mul,hd,hs,mul_zero,mul_zero,hv,hm,localJac_sub,hs,h7,h6]
  norm_num [map_ofNat]
  ring

theorem Band.clear (hp : Band P 6 d a b c) (hq : Band Q 7 d a b c) (ha : a ≠ 0)
    (hb : border P = (Polynomial.X*(Polynomial.X-Polynomial.C a))^6)
    (hc : border Q = (Polynomial.X*(Polynomial.X-Polynomial.C a))^7)
    (hd : x K^5 ∣ P-quad a b c d t^6) :
    ∃ z : K, Band (rest P Q (quad a b c d t) z) 7 d a b c ∧
      x K^5 ∣ rest P Q (quad a b c d t) z := by
  let V := quad a b c d t
  have hv : Band V 1 d a b c := band_quad
  have hs := hq.sub (hv.pow 7)
  obtain ⟨T,z,hT,hz⟩ := hs.variation (by decide) ha (by simp [V,hc])
  refine ⟨z,((hs.sub ((band_four.mul hp).scale z)).scale 6).sub
    ((hv.mul (hp.sub (hv.pow 6))).scale 7),?_⟩
  have ht : border (T-C z*P) = 0 := by simp [hz,hb]
  obtain ⟨S,hS⟩ := x_dvd ht
  apply dvd_sub
  · apply dvd_mul_of_dvd_right
    refine ⟨S,?_⟩
    change Q-V^7-C z*(x K^4*P) = _
    linear_combination hT+x K^4*hS
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _


end J2.Sixfold392
