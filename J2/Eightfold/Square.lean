module

public import J2.Eightfold.Secondary

/-! # One square identity for all eightfold centers in a common column -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] {M H E : Polynomial K} {F : Family K} {a b : K}

/-- The heavy factors occur with exponent eight in the mother and four in
the square identity. The other factors are simple. -/
structure Square (f H M : Polynomial K) : Prop where
  heavy : H ≠ 0
  light : M ≠ 0
  mother : f = H^8*M
  orders : ∀ z : K, M.rootMultiplicity z ≤ 1
  eqn : ∃ (E : Polynomial K) (a b : K), a ≠ 0 ∧ 3*E^2 = C a*M-C b*H^4

namespace Light

variable [CharZero K] [IsAlgClosed K] {A B G D t u R : Polynomial K} {d J : K}

theorem Positions.square (h : Positions F A) (hj : J ≠ 0)
    (he : C J*F.poly^22 = -3*ode F 13 (u^3*t)) (hs : Cuts F.poly G A B u t)
    (hc : t^3+A*t+B = 0) (hr : 4*R = (u*(A+3*t^2))^2) (hk : u^3-3*R = C d*s F^4) :
    ∃ W M : Polynomial K, Square (X^8*F.poly) (X*W) M := by
  obtain ⟨D,hd,hD,hord⟩ := h.factor hj he hs hc hr hk
  obtain ⟨c,W,hn,hw⟩ := pow_of_orders (n := 4) hd (fun z => by
    rcases hord z with ⟨_,h⟩|⟨_,h⟩ <;> rw [h]
    decide)
  have hw' : W ≠ 0 := by intro h; simp [h] at hw; exact hd hw
  have ho (z : K) : D.rootMultiplicity z = 4*W.rootMultiplicity z := by
    rw [hw,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ hw')),
      rootMultiplicity_C,zero_add,order_pow hw']
  have hh : W^8 ∣ F.poly := by
    apply dvd_orders (pow_ne_zero _ hw')
    intro z
    rw [order_pow hw']
    have := ho z
    rcases hord z with h|h <;> omega
  obtain ⟨M,hM⟩ := hh
  have hm : M ≠ 0 := right_ne_zero_of_mul (hM ▸ F.ne)
  have hdv : D ∣ F.poly := by
    apply dvd_orders hd
    intro z
    rcases hord z with h|h <;> omega
  obtain ⟨L,p,hL,hp⟩ := fourth_factor hd hdv hD hr hk
  have hL' : C c*L = W^4*M := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hw')
    rw [show W^4*(C c*L) = D*L by rw [hw]; ring,← hL,hM]
    ring
  have hd' : W^4 ∣ C (3*c)*p^2 := by
    refine ⟨4*M-C (4*d*c^3)*X^4*W^4,?_⟩
    rw [hw] at hp
    simp only [map_mul,map_pow,map_ofNat] at hp ⊢
    linear_combination C c*hp+4*hL'
  rw [(isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hn))).dvd_mul_left,
    show (4:ℕ) = 2*2 by decide,pow_mul,
    UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at hd'
  obtain ⟨E,hE⟩ := hd'
  refine ⟨W,M,mul_ne_zero X_ne_zero hw',hm,by rw [hM,mul_pow,mul_assoc],?_,E,
    4*c⁻¹,4*d*c^2,mul_ne_zero (by norm_num) (inv_ne_zero hn),?_⟩
  · intro z
    have ht := congrArg (rootMultiplicity z) hM
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hw') hm),order_pow hw'] at ht
    have := ho z
    rcases hord z with h|h <;> omega
  · have hi : C c⁻¹*C c = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    apply mul_left_cancel₀ (pow_ne_zero 4 hw')
    rw [hE,hw] at hp
    simp only [map_mul,map_pow,map_ofNat] at hp ⊢
    linear_combination hp+4*C c⁻¹*hL'-4*L*hi

end Light

variable [CharZero K] [IsAlgClosed K] {f : Polynomial K}

omit [CharZero K] [IsAlgClosed K] in
theorem Square.degree (h : Square f H M) :
    f.natDegree = 8*H.natDegree+M.natDegree := by
  rw [h.mother,natDegree_mul (pow_ne_zero _ h.heavy) h.light,natDegree_pow]

omit [CharZero K] [IsAlgClosed K] in
theorem Square.order (h : Square f H M) (z : K) :
    f.rootMultiplicity z = 8*H.rootMultiplicity z+M.rootMultiplicity z := by
  rw [h.mother,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h.heavy) h.light),
    order_pow h.heavy]

theorem Square.lower (h : Square f H M) (hm : 0 < M.natDegree) :
    2*H.natDegree ≤ M.natDegree := by
  obtain ⟨E,a,b,ha,he⟩ := h.eqn
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul,sub_zero] at he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root M (degree_ne_of_natDegree_ne hm.ne')
    have ho := (rootMultiplicity_pos h.light).mpr hz
    have ho' := h.orders z
    rw [← map_ofNat (C : K →+* Polynomial K) 3] at he
    have hne := mul_ne_zero (C_ne_zero.mpr ha) h.light
    have hc := congrArg (rootMultiplicity z) he
    have hn : C (3:K)*E^2 ≠ 0 := he.trans_ne hne
    have hE : E ≠ 0 := by rintro rfl; simp at hn
    rw [rootMultiplicity_mul hn,rootMultiplicity_mul hne,
      rootMultiplicity_C,rootMultiplicity_C,order_pow hE] at hc
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (by decide : 0 < 2)
  have hn : v ≠ 0 := by rintro rfl; simp [hb] at hv
  have hf : C a*M = (C t*E+C v*H^2)*(C t*E-C v*H^2) := by
    rw [← sq_sub_sq,mul_pow,mul_pow,← map_pow,← map_pow,ht,hv,map_ofNat,map_neg]
    linear_combination -he
  have h₁ : C t*E+C v*H^2 ∣ C a*M := ⟨_,hf⟩
  have h₂ : C t*E-C v*H^2 ∣ C a*M := by rw [hf]; exact dvd_mul_left ..
  have h₀ := mul_ne_zero (C_ne_zero.mpr ha) h.light
  have hd := (natDegree_sub_le ..).trans
    (max_le (natDegree_le_of_dvd h₁ h₀) (natDegree_le_of_dvd h₂ h₀))
  rw [show C t*E+C v*H^2-(C t*E-C v*H^2) = C (2*v)*H^2 by rw [map_mul,map_ofNat]; ring,
    natDegree_C_mul (mul_ne_zero (by norm_num) hn),natDegree_pow,natDegree_C_mul ha] at hd
  exact hd

omit [IsAlgClosed K] in
theorem Square.even_large (h : Square f H M) (hm : 4*H.natDegree < M.natDegree) :
    ∃ n, M.natDegree = 2*n := by
  obtain ⟨E,a,b,ha,he⟩ := h.eqn
  have hl : (C b*H^4).natDegree < (C a*M).natDegree := by
    rw [natDegree_C_mul ha]
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_pow]; exact hm)
  have hh := congrArg natDegree he
  rw [natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_C_mul ha,
    ← map_ofNat (C : K →+* Polynomial K) 3,natDegree_C_mul (by norm_num),natDegree_pow] at hh
  exact ⟨_,hh.symm⟩

end J2.Eightfold
