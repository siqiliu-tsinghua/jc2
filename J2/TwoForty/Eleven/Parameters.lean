module

public import J2.Eleven.Angle

/-! # Solving both components of the two higher variations -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial GD Eleven

variable {K : Type*} [Field K] {P Q A B : Plane K} {t b κ : K}
    {f g p q S T U V H W R : Polynomial K} {i j m n : ℕ}


variable [CharZero K]

theorem companion (h : Angle f g κ) (he : 4*g*p-3*f*q = C κ*H)
    (ht : theta m 3 f H = (m:Polynomial K)*(X^2*p)) :
    theta m 4 g H = (m:Polynomial K)*(X^2*q) := by
  have hf : f ≠ 0 := by intro h₀; have := h.da; simp [h₀] at this
  rw [theta_eq] at ht ⊢
  push_cast at ht ⊢
  apply mul_left_cancel₀ (mul_ne_zero (show (3:Polynomial K) ≠ 0 by norm_num) hf)
  linear_combination 4*g*ht+(m:Polynomial K)*X^2*he-(m:Polynomial K)*X*H*h.eqn

def act (r : ℕ) (f U : Polynomial K) :=
  (5*GD.radial f-2*(r:Polynomial K)*f)*U-(r:Polynomial K)*f*GD.radial U

omit [CharZero K] in
theorem act_eq (he : theta 5 n f (X^2*U) = (↑(5:ℕ):Polynomial K)*(X^2*p)) :
    5*p = act n f U := by
  rw [theta_eq,derivative_mul,derivative_pow,derivative_X] at he
  push_cast at he
  rw [map_ofNat] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
  unfold act GD.radial
  linear_combination -he

theorem layer₂ (h : Angle f g κ) (hv : Variation 5 f g p q)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hd : p.natDegree ≤ 9) :
    ∃ U, U.natDegree ≤ 13 ∧ 5*p = act 3 f U ∧ 5*q = act 4 g U := by
  obtain ⟨N,hn,he,ht⟩ := h.parameter hp hq hv
  have hb : N.natDegree ≤ 15 := by
    by_contra! hh
    have := resonance h.da hd ht (by omega)
    omega
  obtain ⟨U,rfl⟩ := hn
  refine ⟨U,?_,act_eq ht,act_eq (companion h he ht)⟩
  by_cases hu : U = 0
  · simp [hu]
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hb
  omega

theorem trim_third (h : Angle f g κ) (hp : p.natDegree ≤ 9)
    (hN : X^2 ∣ H) (ht : theta 4 3 f H = (↑(4:ℕ):Polynomial K)*(X^2*p)) :
    ∃ u v c : K, H = X*(C v*X+C u)+C c*g := by
  obtain ⟨c,hc⟩ : ∃ c : K, (H-C c*g).natDegree ≤ 2 := by
    by_cases hn : H.natDegree ≤ 2
    · exact ⟨0,by simpa⟩
    have hh := resonance h.da hp ht (by omega)
    obtain ⟨c,hc⟩ := lower_natDegree (f := g) (h := H)
      (by intro he; have := h.db; simp [he] at this)
      (by intro he; simp [he] at hn) (by rw [h.db]; omega) (by omega)
    refine ⟨c,?_⟩
    have hw : theta 4 3 f (H-C c*g) =
        (↑(4:ℕ):Polynomial K)*(X^2*(p-C (c*κ/4))) := by
      rw [theta_sub,theta_scale,ht,theta_eq]
      have he : (4:Polynomial K)*C (c*κ/4) = C c*C κ := by
        rw [← map_ofNat C (n := 4),← map_mul,← map_mul]; field_simp
      push_cast
      linear_combination -C c*X*h.eqn+X^2*he
    by_contra! hv
    have := resonance h.da (show (p-C (c*κ/4)).natDegree ≤ 9 by
      exact (natDegree_sub_le ..).trans (max_le hp (by simp))) hw hv
    omega
  have hw : X ∣ H-C c*g := dvd_sub ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hN) (dvd_mul_of_dvd_right (X_dvd_iff.mpr h.zb) _)
  obtain ⟨Z,hZ⟩ := hw
  have hd : Z.natDegree ≤ 1 := by
    by_cases hz : Z = 0
    · simp [hz]
    rw [hZ,natDegree_mul X_ne_zero hz,natDegree_X] at hc
    omega
  obtain ⟨v,u,hu⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  exact ⟨u,v,c,sub_eq_iff_eq_add.mp (by rw [hZ,hu])⟩

def side (r : ℕ) (f : Polynomial K) (u v : K) :=
  C u*(4*GD.radial f-(r:Polynomial K)*f)+C v*X*(4*GD.radial f-2*(r:Polynomial K)*f)

theorem layer₃ (h : Angle f g κ) (hv : Variation 4 f g p q) (hq : q.coeff 0 = 0)
    (hd : p.natDegree ≤ 9) :
    ∃ u v d : K, 4*X*p = side 3 f u v+C d*X ∧ 4*X*q = side 4 g u v := by
  have he : Variation 4 f g (p-C (p.coeff 0)) q := by
    unfold Variation at hv ⊢
    rw [map_sub,derivative_C]
    push_cast at hv ⊢
    linear_combination hv
  obtain ⟨N,hn,hm,ht⟩ := h.parameter (by simp) hq he
  have hw := companion h hm ht
  obtain ⟨u,v,c,hc⟩ := trim_third h
    (show (p-C (p.coeff 0)).natDegree ≤ 9 from
      (natDegree_sub_le ..).trans (max_le hd (by simp))) hn ht
  rw [hc] at ht hw
  simp only [theta_eq,derivative_add,derivative_mul,derivative_C,derivative_X] at ht hw
  refine ⟨u,v,4*p.coeff 0+c*κ,?_,?_⟩
  · unfold side GD.radial
    rw [map_add,map_mul,map_mul,map_ofNat]
    push_cast at ht ⊢
    apply mul_left_cancel₀ X_ne_zero
    linear_combination -ht+C c*X*h.eqn
  unfold side GD.radial
  push_cast at hw ⊢
  apply mul_left_cancel₀ X_ne_zero
  linear_combination -hw

end J2.TwoForty.AtEleven
