module

public import J2.Twenty345.Variation.Linear

/-! # Effect of the second variation on the weighted residue -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}
variable {L : K[X]} {w d : K}

omit [CharZero K] in
theorem amount (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (hl : L.natDegree ≤ 1) (hp : 3*p = 2*C (L.coeff 1)*A-3*derivative A*L+C d)
    (hq : 3*q = 3*C (L.coeff 1)*B-3*derivative B*L)
    (hu : Amplitude A B u)
    (hv : Amplitude (A^2) (A*(C w*q+C a*B)-p*(C w*B)) v) :
    3*v = (4*L.coeff 1*w+3*a)*u := by
  have hd := Amplitude.deriv (by omega : 2 ≤ A.natDegree) (L*B)
  have hs : Amplitude (A^2) B 0 := Amplitude.small (by rw [hb,natDegree_pow,ha]; decide)
  have hL : derivative L = C (L.coeff 1) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hl]
    simp [derivative_mul]
  have ht := ((hu.extend.scale (4*L.coeff 1*w+3*a)).sub
    (hd.scale (3*w))).sub (hs.scale (w*d))
  simp only [mul_zero,sub_zero] at ht
  apply (hv.scale 3).unique
  apply ht.congr
  refine ⟨0,?_⟩
  rw [mul_zero]
  simp only [derivative_mul,hL,map_add,map_mul,map_ofNat]
  linear_combination C w*A*hq - C w*B*hp

theorem terminal (hA : (border U).natDegree = 6) (hB : (border V).natDegree = 9)
    (hj : localJac 2 3 U V = MvPolynomial.C J) (hn : J ≠ 0)
    (hu : coeffX U 1 = 0) (hp : (coeffX U 2).natDegree ≤ 6) :
    ∃ c : K, 3*(coeffX U 2).coeff 6 = -16*c*(border U).coeff 6 ∧
      ∀ {G : Plane K} {u v w a : K}, border G = C w → coeffX G 1 = 0 → coeffX G 2 = C a →
      Amplitude (border U) (border V) u → AtIndex U (G*V) 6 3 2 v →
      3*v = (4*c*w+3*a)*u := by
  have hj₀ := congrArg border hj
  rw [border_localJac,border_C] at hj₀
  norm_num at hj₀
  have hj₂ := congrArg (fun W => coeffX W 2) hj
  rw [show MvPolynomial.C J = x K^0*vertical (C J) by simp,coeffX_x_vertical] at hj₂
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hj₂
  norm_num [hu] at hj₂
  obtain ⟨L,d,hl,hl₁,hl₂,hc⟩ := stretch (p := coeffX U 2) (q := coeffX V 2) hA hB
    (by linear_combination hj₀) hn hp (by linear_combination hj₂)
  refine ⟨_,hc,?_⟩
  intro G u v w a h₀ h₁ h₂ h₃ h₄
  have hh := h₄.amplitude (by decide) (by decide) hA (.inr rfl) (fun _ => hu)
  rw [next_product (.inr rfl) (fun _ => .inl h₁),map_mul,h₀,h₂] at hh
  exact amount hA hB hl hl₁ hl₂ h₃ hh

end J2.Twenty345.Variation
