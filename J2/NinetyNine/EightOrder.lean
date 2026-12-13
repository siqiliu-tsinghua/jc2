module

public import J2.NinetyNine.EightRows
public import J2.Lower.Exact

/-!
# Order twenty-two at every light root

The inhomogeneous row determines both the maximal power of the light
factor in the quadratic remainder and a small auxiliary polynomial G.
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open Polynomial

variable {K : Type*} [Field K] {f g U t A B H : Polynomial K} {J z : K}
  {F : Family K} {k m : ℕ}

theorem cubic_degree (ha : A.natDegree ≤ 2*m) (hb : B.natDegree ≤ 3*m)
    (he : t^3+A*t+B = 0) : t.natDegree ≤ m := by
  have ht : t^3 = -(A*t+B) := by linear_combination he
  have hd := congrArg natDegree ht
  rw [natDegree_pow,natDegree_neg] at hd
  have hle := hd.le.trans (natDegree_add_le _ _)
  have := natDegree_mul_le (p := A) (q := t)
  omega

theorem ode_factor (hF : F.poly = (X-C z)*H) (h : f = (X-C z)^k*g) :
    ode F 13 f = (X-C z)^k*(13*M F*g-3*X*H*((k:Polynomial K)*g+(X-C z)*derivative g)) := by
  have hd : (X-C z)*derivative f =
      (X-C z)^k*((k:Polynomial K)*g+(X-C z)*derivative g) := by
    rw [h,derivative_mul,mul_add,← mul_assoc,scaled_derivative_pow,derivative_X_sub_C]
    ring
  rw [ode,D,hF,Int.cast_ofNat]
  linear_combination 13*M F*h - 3*X*H*hd

theorem root (hj : J ≠ 0) (he : C J*F.poly^22 = -3*ode F 13 (U^3*t))
    (hz : U.eval z = 0) : F.poly.eval z = 0 := by
  have hh := congrArg (eval z) he
  norm_num [ode,derivative_mul,derivative_pow,hz,eval_ofNat] at hh
  exact hh.resolve_left hj

def aux (P Q : Polynomial K) := eulerOp 13 1 P * Q + P*eulerOp 0 3 Q

theorem factor_aux (F : Family K) (g : Polynomial K) :
    ode F 13 (F.poly^22*g) = F.poly^22*aux F.poly g := by
  norm_num [ode,M,D,aux,eulerOp,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem euler_le (a b : ℤ) (p : Polynomial K) : (eulerOp a b p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_eulerOp,coeff_eq_zero_of_natDegree_lt hn,mul_zero]

variable [CharZero K]

theorem order_at (hz : F.poly.eval z = 0) (ha : ¬ 3 ∣ F.poly.rootMultiplicity z)
    (hj : J ≠ 0) (hf : f ≠ 0) (he : C J*F.poly^22 = -3*ode F 13 f) :
    f.rootMultiplicity z = 21*F.poly.rootMultiplicity z+1 := by
  classical
  obtain ⟨H,hH,h₀⟩ := order_factor F.ne z
  obtain ⟨g,hg,hn⟩ := order_factor hf z
  let k := f.rootMultiplicity z
  let a := F.poly.rootMultiplicity z
  let T := X-C z
  let U := (a:Polynomial K)*H+T*derivative H
  let V := (k:Polynomial K)*g+T*derivative g
  let W := 13*(T*H+5*X*U)*g-3*X*H*V
  have hU : T*derivative F.poly = T^a*U := at_order_derivative hH
  have hV : T*derivative f = T^k*V := at_order_derivative hg
  have hh : W.eval z ≠ 0 := by
    have ht : W.eval z = ((65*a-3*k:ℤ):K)*z*H.eval z*g.eval z := by
      simp [W,T,U,V,eval_ofNat]
      ring
    rw [ht]
    have : ¬ 3 ∣ a := ha
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (F.nonzero hz))
      h₀) hn
  have ht : T*ode F 13 f = T^(a+k)*W := by
    rw [ode,M,D,Int.cast_ofNat,pow_add]
    change F.poly = T^a*H at hH
    change f = T^k*g at hg
    calc
      _ = 13*(T*F.poly+5*X*(T*derivative F.poly))*f-3*X*F.poly*(T*derivative f) := by ring
      _ = _ := by rw [hU,hV,hH,hg]; unfold W; ring
  have hw : W ≠ 0 := fun h => hh (by rw [h,eval_zero])
  have h₁ : T*(C J*F.poly^22) = C (-3:K)*(T^(a+k)*W) := by
    rw [he,← ht,map_neg,map_ofNat]
    ring
  have h₂ := congrArg (rootMultiplicity z) h₁
  have hα : T ≠ 0 := X_sub_C_ne_zero z
  have hT : T.rootMultiplicity z = 1 := by simp [T,rootMultiplicity_X_sub_C]
  rw [rootMultiplicity_mul (mul_ne_zero hα (mul_ne_zero (C_ne_zero.mpr hj) (pow_ne_zero _ F.ne))),
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hj) (pow_ne_zero _ F.ne)),
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (by norm_num : (-3:K) ≠ 0))
      (mul_ne_zero (pow_ne_zero _ hα) hw)),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hα) hw),rootMultiplicity_C,
    rootMultiplicity_C,order_pow F.ne,order_pow hα,hT,rootMultiplicity_eq_zero hh] at h₂
  unfold a k at h₂
  omega

theorem order_eq (hs : F.Simple) (hz : F.poly.eval z = 0) (hj : J ≠ 0) (hf : f ≠ 0)
    (he : C J*F.poly^22 = -3*ode F 13 f) : f.rootMultiplicity z = 22 := by
  rw [order_at hz (by rw [hs.order hz]; decide) hj hf he,hs.order hz]

theorem aux_degree (hd : 0 < f.natDegree) (hg : g ≠ 0)
    (he : C J = -3*aux f g) : f.natDegree+3*g.natDegree = 13 := by
  have hf : f ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; contradiction
  have ht := congrArg (fun p : Polynomial K => p.coeff (f.natDegree+g.natDegree)) he
  rw [coeff_C,ite_eq_right (by omega),neg_mul,coeff_neg,coeff_ofNat_mul,aux,coeff_add,
    coeff_mul_add_eq_of_natDegree_le (euler_le _ _ _) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_le _ _ _),coeff_eulerOp,coeff_eulerOp,
    eq_comm,neg_eq_zero] at ht
  have hh := (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have h : ((13-(f.natDegree:ℤ)-3*g.natDegree:ℤ):K) = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg))
    simp only [coeff_natDegree] at hh
    push_cast at hh ⊢
    linear_combination hh
  have := Int.cast_eq_zero.mp h
  omega

variable [IsAlgClosed K]

theorem product_shape (hs : F.Simple) (hf : 0 < F.poly.natDegree) (hj : J ≠ 0)
    (he : C J*F.poly^22 = -3*ode F 13 (U^3*t)) :
    ∃ L G : Polynomial K, L ≠ 0 ∧ G ≠ 0 ∧ F.poly^7 = U*L ∧
      U^3*t = F.poly^22*G ∧ C J = -3*aux F.poly G ∧ F.poly.natDegree+3*G.natDegree = 13 := by
  have hn : U^3*t ≠ 0 := by
    intro hz
    rw [hz] at he
    simp [ode,hj,F.ne] at he
  have hu : U ≠ 0 := fun h => hn (by simp [h])
  have h₁ : U ∣ F.poly^7 := by
    apply dvd_orders hu
    intro z
    by_cases hz : U.eval z = 0
    · have hv := root hj he hz
      have hh := order_eq hs hv hj hn he
      rw [rootMultiplicity_mul hn,order_pow hu] at hh
      rw [order_pow F.ne,hs.order hv]
      omega
    · rw [rootMultiplicity_eq_zero hz]; exact Nat.zero_le _
  have h₂ : F.poly^22 ∣ U^3*t := by
    apply dvd_orders (pow_ne_zero _ F.ne)
    intro z
    rw [order_pow F.ne]
    by_cases hz : F.poly.eval z = 0
    · rw [hs.order hz,order_eq hs hz hj hn he,mul_one]
    · rw [rootMultiplicity_eq_zero hz,mul_zero]; exact Nat.zero_le _
  obtain ⟨L,hL⟩ := h₁
  obtain ⟨G,hG⟩ := h₂
  have hg : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hn)
  have hh : C J = -3*aux F.poly G := by
    rw [hG,factor_aux,mul_left_comm (-3:Polynomial K),mul_comm (C J)] at he
    exact mul_left_cancel₀ (pow_ne_zero _ F.ne) he
  exact ⟨L,G,right_ne_zero_of_mul (hL ▸ pow_ne_zero 7 F.ne),hg,hL,hG,hh,aux_degree hf hg hh⟩

theorem degree_budget (hs : F.Simple) (hf : 0 < F.poly.natDegree) (hj : J ≠ 0)
    (he : C J*F.poly^22 = -3*ode F 13 (U^3*t)) (ht : t.natDegree ≤ F.step) :
    ∃ L G : Polynomial K, L ≠ 0 ∧ G ≠ 0 ∧ F.poly^7 = U*L ∧ C J = -3*aux F.poly G ∧
      F.poly.natDegree+3*G.natDegree = 13 ∧
      F.poly.natDegree+G.natDegree+3*L.natDegree ≤ F.step := by
  obtain ⟨L,G,hl,hg,hL,hG,hh,hd⟩ := product_shape hs hf hj he
  have hu : U ≠ 0 := left_ne_zero_of_mul (hL ▸ pow_ne_zero 7 F.ne)
  have ht' : t ≠ 0 := right_ne_zero_of_mul (hG.symm ▸ mul_ne_zero (pow_ne_zero 22 F.ne) hg)
  have h₁ := congrArg natDegree hL
  have h₂ := congrArg natDegree hG
  rw [natDegree_pow,natDegree_mul hu hl] at h₁
  rw [natDegree_mul (pow_ne_zero _ hu) ht',natDegree_mul (pow_ne_zero _ F.ne) hg,
    natDegree_pow,natDegree_pow] at h₂
  exact ⟨L,G,hl,hg,hL,hh,hd,by omega⟩

end J2.NinetyNine.Eight
