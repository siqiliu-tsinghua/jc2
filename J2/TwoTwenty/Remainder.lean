module

public import J2.TwoTwenty.Flow

/-! # The homogeneous second correction and its degree bound -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K]
  {r s : ℕ} {δ J : K} {f g F G H I U V b : Polynomial K}

def defect (δ : K) (U V : Polynomial K) := 3*(C δ*X)*(V-4*U-C δ*X)

def remainder (r : ℕ) (δ : K) (U V f F H : Polynomial K) :=
  10*H-5*flow r 1 U V F-(r:Polynomial K)*defect δ U V*f

theorem linear_combine (r s : ℕ) (f g H I u v A : Polynomial K) :
    linear r s 2 f g (10*H-5*u-(r:Polynomial K)*A*f) (10*I-5*v-(s:Polynomial K)*A*g) =
      10*linear r s 2 f g H I - 5*linear r s 2 f g u v -
        linear r s 2 f g ((r:Polynomial K)*A*f) ((s:Polynomial K)*A*g) := by
  simp only [linear,pair,GD.radial,map_sub,derivative_mul,derivative_natCast,
    derivative_ofNat,Nat.cast_zero,Nat.cast_ofNat]
  ring

theorem Rows.homogeneous (h : Rows r s δ J f g F G H I) (hrs : r+s = 7)
    (hv : First r s δ f g F G U V) :
    linear r s 2 f g (remainder r δ U V f F H) (remainder s δ U V g G I) = 0 := by
  have ht := transported hrs hv
  rw [h.first,source_change hv] at ht
  rw [remainder,remainder,linear_combine,vertical,h.pure.eqn,← Nat.cast_add,hrs,defect]
  push_cast
  linear_combination 10*h.second - 5*ht

theorem First.degree_defect (h : First r s δ f g F G U V) :
    (defect δ U V).natDegree ≤ 2 := by
  have hu : (4*U).natDegree ≤ 1 := by
    rw [← map_ofNat C 4]
    exact (natDegree_C_mul_le ..).trans h.du
  have hx : (C δ*X).natDegree ≤ 1 := (natDegree_C_mul_le ..).trans_eq natDegree_X
  have hd : (3*(C δ*X)).natDegree ≤ 1 := by
    rw [← map_ofNat C 3]
    exact (natDegree_C_mul_le ..).trans hx
  exact natDegree_mul_le.trans (Nat.add_le_add hd
    ((natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le h.dv hu)) hx)))

theorem remainder_degree {n : ℕ} {f₁ g₁ F₁ G₁ : Polynomial K} {r₁ s₁ : ℕ}
    (h : First r₁ s₁ δ f₁ g₁ F₁ G₁ U V)
    (hf : f.natDegree ≤ n) (hF : F.natDegree ≤ n+1) (hH : H.natDegree ≤ n+2) :
    (remainder r δ U V f F H).natDegree ≤ n+2 := by
  have ht : ((((r:Polynomial K)-↑(1:ℕ))*V+5*(↑(1:ℕ):Polynomial K)*U)).natDegree ≤ 1 := by
    rw [Nat.cast_one,mul_one,← map_ofNat C 5,← map_natCast C,← map_one C,← map_sub]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.dv)
      ((natDegree_C_mul_le ..).trans h.du))
  have hw : (flow r 1 U V F).natDegree ≤ n+2 :=
    (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ht hF).trans (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add h.du ((GD.radial_le F).trans hF)).trans (by omega))))
  rw [remainder,← map_ofNat C 10,← map_ofNat C 5,← map_natCast C r,mul_assoc (C (r:K))]
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hH)
      ((natDegree_C_mul_le ..).trans hw)))
    ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans ((Nat.add_le_add h.degree_defect hf).trans (by omega)))))

theorem second_factor [CharZero K] (hp : Pure r s f g J) (hrs : r+s = 7)
    (hr : 0 < r) (he : linear r s 2 f g H I = 0)
    (hd : (wedge r s f g H I).natDegree ≤ 33) :
    ∃ T : Polynomial K, T.natDegree ≤ 23 ∧
      5*X^21*H = operator r 5 0 f T ∧ 5*X^21*I = operator s 5 0 g T := by
  have h₁ := cramer_first (show r+s = 5+2 from hrs) f g H I
  have h₂ := cramer_second (show r+s = 5+2 from hrs) f g H I
  rw [hp.eqn,he,mul_zero,zero_add,show 5*2 = 10 from rfl] at h₁ h₂
  have hh : X^10 ∣ wedge r s f g H I := by
    apply operator_low hr (m := 5) (n := 10) hp.f0 _ (by omega)
    rw [← h₁]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow X (by decide : 10 ≤ 31)) _) _) _
  obtain ⟨T,ht,hw⟩ := extract hp.jn (k := 10) (n := 23) hd hh
  rw [hw,shift_operator] at h₁ h₂
  have hn : C J*X^10 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hp.jn) (pow_ne_zero _ X_ne_zero)
  refine ⟨T,ht,?_,?_⟩ <;> apply mul_left_cancel₀ hn <;> rw [operator] <;> push_cast at *
  · linear_combination h₁
  · linear_combination h₂

theorem LocalFrame.second_vector [CharZero K] (h : LocalFrame r s δ J f g F G H I)
    (hv : First r s δ f g F G U V) :
    ∃ T : Polynomial K, T.natDegree ≤ 23 ∧
      5*X^21*remainder r δ U V f F H = operator r 5 0 f T := by
  have hr := h.types
  have hrs : r+s = 7 := by omega
  obtain ⟨T,ht,he,_⟩ := second_factor h.pure hrs (by omega) (h.toRows.homogeneous hrs hv)
    (wedge_degree r s
      ((Nat.add_le_add h.pure.df.le (remainder_degree hv h.pure.dg.le h.dG h.dI)).trans (by omega))
      ((Nat.add_le_add h.pure.dg.le (remainder_degree hv h.pure.df.le h.dF h.dH)).trans (by omega)))
  exact ⟨T,ht,he⟩

theorem Frame.second_vector [CharZero K] (h : Frame r s δ J f g F G H I b)
    (hv : First r s δ f g F G U V) :
    ∃ T : Polynomial K, T.natDegree ≤ 23 ∧
      5*X^21*remainder r δ U V f F H = operator r 5 0 f T :=
  h.toLocalFrame.second_vector hv

end J2.TwoTwenty
