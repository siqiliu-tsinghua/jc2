module

public import J2.ThreeSixes.Quadratic
public import J2.FourSix.Cube
public import J2.FourSix.Lower

/-! # Reading the quadratic residual at each low weight -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G D E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J r s v γ : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

theorem Reduction.peak (h : Reduction P E R D L d) (hf : Frame P Q f J z a d) :
    ∃ b c : K, b ≠ 0 ∧ D = MvPolynomial.C b*quadWeight d+x K*MvPolynomial.C c := by
  have he := congrArg border h.eqn
  simp only [map_add,map_mul,map_pow,map_ofNat,hf.face.first,border_x,
    zero_pow (by decide : 13 ≠ 0),zero_pow (by decide : 6 ≠ 0),mul_zero,zero_mul,add_zero] at he
  have hc : 16*f^2*border D = -8*(border R)^3 := by linear_combination he
  have hn := mul_ne_zero (show (-8:K[X]) ≠ 0 by norm_num) (pow_ne_zero 3 h.nz)
  have hu := mul_ne_zero (show (16:K[X]) ≠ 0 by norm_num) (pow_ne_zero 2 hf.face.monic.ne_zero)
  have hm := hc.trans_ne hn
  have hd := right_ne_zero_of_mul hm
  have hl := congrArg (rootMultiplicity 0) hc
  rw [rootMultiplicity_mul hm,rootMultiplicity_mul hu,rootMultiplicity_mul hn,
    order_pow hf.face.monic.ne_zero,hf.roots.origin,order_pow h.nz,
    ← map_ofNat (C : K →+* K[X]) 16,show (-8:K[X]) = C (-8) by simp [map_ofNat],
    rootMultiplicity_C,rootMultiplicity_C] at hl
  have ht : (border D).natDegree ≤ 2 := by
    have hw := low_border (m := 3) (P := D) (h.deg.vertical_degree.mono (by decide))
    rw [degree_eq_natDegree hd] at hw
    exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hw)
  have hh := h.light
  have := order_le_degree (border D) 0
  obtain ⟨b,hb,hb'⟩ := full_multiplicity hd (show (border D).natDegree = 2 by omega)
    (show (border D).rootMultiplicity 0 = 2 by omega)
  simp only [map_zero,sub_zero] at hb'
  obtain ⟨U,he⟩ := x_dvd (show border (D-MvPolynomial.C b*quadWeight d) = 0 by
    simp [quadWeight,hb',pow_two])
  have hr := h.deg.sub ((Rim.quadratic d).2.C_mul b)
  rw [he,← pow_one (x K)] at hr
  obtain ⟨c,rfl⟩ := DoubleRim.constant (DoubleRim.unpad hr rfl)
  exact ⟨b,c,hb,by linear_combination he⟩

omit [CharZero K] in
theorem Reduction.cube (h : Reduction P E R D L d) (hi : i+k ≤ 6+m) (hm : m ≤ 6)
    (hp : zoom n 1 P = x K^i*U) (hv : zoom n 1 D = x K^k*V)
    (he : zoom n 1 E = x K^m*T) :
    ∃ g : K[X], g^3 = -16*border U*border V + 0^(6+m-(i+k))*(64*border T) := by
  have hs := congrArg (zoom n 1) h.eqn
  have hx : zoom n 1 (x K) = x K := by simp [zoom]
  simp only [map_add,map_mul,map_pow,map_ofNat,hx,hp,he,hv] at hs
  have hc : (2*zoom n 1 R)^3 =
      x K^(i+k)*(-16*U*V+x K^(6+m-(i+k))*(64*T-x K^(13-(6+m))*zoom n 1 L)) := by
    rw [mul_add (x K^(i+k)),← mul_assoc (x K^(i+k)) (x K^(6+m-(i+k))),← pow_add,
      show i+k+(6+m-(i+k)) = 6+m by omega,mul_sub,← mul_assoc (x K^(6+m))
      (x K^(13-(6+m))),← pow_add,show 6+m+(13-(6+m)) = 13 by omega,pow_add,pow_add]
    linear_combination hs
  obtain ⟨g,hg⟩ := FourSix.cube_row hc
  refine ⟨g,?_⟩
  rw [← hg]
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,border_x,
    zero_pow (by omega : 13-(6+m) ≠ 0),zero_mul,sub_zero]

end J2.ThreeSixes
