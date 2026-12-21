module

public import J2.Pair400.Obstruction

/-! # 第二修正中常数共振参数为零的情形 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

local notation "D" => GD.radial
variable {T : K[X]} {h : K}

def response (k : K[X]) (u h c : K) (T : K[X]) :=
  k*D T-5*D k*T + X^21*(C h*correction 0 k (horizontal u) (verticalPart u)+C c*(X*k))

structure Balanced (k : K[X]) (u h c : K) (T : K[X]) : Prop where
  deg : T.natDegree ≤ 22
  eqn : X^31 ∣ response k u h c T

def affine (k : K[X]) (a w : K) :=
  C a*(21*k-5*D k)+X*(C w*(22*k-5*D k))

theorem free_affine (k : K[X]) (a w : K) :
    free k (C w*X+C a) = affine k a w := by
  have hx : D (C w*X+C a) = C w*X := by
    rw [GD.radial,derivative_add,derivative_C_mul,derivative_X,derivative_C,add_zero,mul_one,
      mul_comm]
  rw [free,hx,affine]
  ring

theorem aff_zero (k : K[X]) (a w : K) :
    (affine k a w).coeff 0 = 21*a*k.coeff 0 := by
  rw [affine,coeff_add,coeff_C_mul,coeff_X_mul_zero,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,
    GD.radial_coeff]
  push_cast
  ring

theorem aff_succ (k : K[X]) (a w : K) (i : ℕ) :
    (affine k a w).coeff (i+1) = (21-5*(i+1:K))*a*k.coeff (i+1)+
      (22-5*(i:K))*w*k.coeff i := by
  simp only [affine,coeff_add,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_ofNat_mul,
    GD.radial_coeff,Nat.cast_succ]
  ring

variable [CharZero K]

theorem Balanced.split (hb : Balanced k u h c T) (hk : k.coeff 0 = 1) (hz : T.coeff 0 = 0) :
    ∃ a w : K, T = X^21*(C w*X+C a) ∧
      X^10 ∣ affine k a w+(C h*correction 0 k (horizontal u) (verticalPart u)+C c*(X*k)) := by
  have hp := hb.eqn
  unfold response at hp
  have hv : X^21 ∣ k*D T-5*D k*T :=
    (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow X (by decide : 21 ≤ 31)).trans hp)
  have ho : X^21 ∣ operator 1 5 0 k T := by
    simpa [operator,mul_assoc] using hv
  obtain ⟨Z,hZ⟩ := operator_low (by decide : 0 < 1) hk ho (fun _ => hz)
  have hd : Z.natDegree ≤ 1 := by
    by_cases hn : Z = 0
    · simp [hn]
    have hh := hb.deg
    rw [hZ,natDegree_X_pow_mul _ hn] at hh
    omega
  refine ⟨Z.coeff 0,Z.coeff 1,by rw [← eq_X_add_C_of_natDegree_le_one hd,hZ],?_⟩
  rw [← free_affine,← eq_X_add_C_of_natDegree_le_one hd]
  rw [hZ,D_mul,D_X_pow] at hp
  apply (mul_dvd_mul_iff_left (pow_ne_zero 21 (X_ne_zero (R := K)))).mp
  rw [← pow_add]
  convert hp using 1
  unfold free
  push_cast
  ring
theorem affine_rows (hk : k.coeff 0 = 1)
    (hh : X^10 ∣ affine k a w+(C h*correction 0 k (horizontal u) (verticalPart u)+C c*(X*k))) :
    ShortRows (3/13) (9/2) k.coeff ⟨h,h*u,h*u^2,c,0,a,w⟩ := by
  refine ⟨rfl,by dsimp; ring,?_,?_,?_⟩
  · have hx := X_pow_dvd_iff.mp hh 0 (by decide)
    rw [coeff_add,aff_zero,coeff_add,coeff_C_mul,correction_zero,coeff_C_mul,coeff_X_mul_zero,
      hk] at hx
    simp only [start]
    linear_combination hx
  · have hx := X_pow_dvd_iff.mp hh 1 (by decide)
    rw [coeff_add,aff_succ k a w 0,coeff_add,coeff_C_mul,correction_one,coeff_C_mul,
      coeff_X_mul k 0,hk,Nat.cast_zero,zero_add] at hx
    simp only [start,middle]
    linear_combination hx
  · intro j hj
    have hx := X_pow_dvd_iff.mp hh (j+2) (by omega)
    rw [coeff_add,aff_succ k a w (j+1),coeff_add,coeff_C_mul,correction_more,coeff_C_mul,
      coeff_X_mul k (j+1)] at hx
    simp only [sixRow,start,middle]
    push_cast at hx
    linear_combination hx

theorem Balanced.zero [IsAlgClosed K] (hb : Balanced k u h c T) (hk : Root k)
    (hz : T.coeff 0 = 0) : h = 0 ∧ c = 0 ∧ T = 0 := by
  obtain ⟨a,w,he,hx⟩ := hb.split hk.unit hz
  have hr := affine_rows hk.unit hx
  have hi : ¬ Coords.active (⟨h,h*u,h*u^2,c,0,a,w⟩ : Coords K) :=
    fun hp => hk.obstruction ⟨_,hp,hr⟩
  simp only [Coords.active,not_or,not_not] at hi
  obtain ⟨rfl,_,_,rfl,_,rfl,rfl⟩ := hi
  simp [he]

omit [CharZero K] in
theorem Balanced.combine (hs : Balanced k u 1 c T) (ht : Balanced k u 1 d Z) (a b : K) :
    Balanced k u (a-b) (a*c-b*d) (C a*T-C b*Z) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le ?_ ?_),?_⟩
  · exact (natDegree_C_mul_le ..).trans hs.deg
  · exact (natDegree_C_mul_le ..).trans ht.deg
  have hh := dvd_sub (dvd_mul_of_dvd_right hs.eqn (C a)) (dvd_mul_of_dvd_right ht.eqn (C b))
  convert hh using 1
  have he : D (C a*T-C b*Z) = C a*D T-C b*D Z := by
    rw [← D_const,← D_const,GD.radial,map_sub,mul_sub]; rfl
  simp only [response,he,map_sub,map_mul,map_one]
  ring

theorem Balanced.unique [IsAlgClosed K] (hs : Balanced k u 1 c T)
    (ht : Balanced k u 1 d Z) (hk : Root k) : c = d ∧ T = Z := by
  have hh := (hs.combine ht (Z.coeff 0) (T.coeff 0)).zero hk (by
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,mul_comm,sub_self])
  have he := sub_eq_zero.mp hh.1
  have h' := (hs.combine ht 1 1).zero hk (by rw [map_one,one_mul,one_mul,coeff_sub,he,sub_self])
  simpa [sub_eq_zero] using h'.2

end J2.Pair400
