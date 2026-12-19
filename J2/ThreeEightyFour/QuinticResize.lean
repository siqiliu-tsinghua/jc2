module

public import J2.ThreeEightyFour.QuinticStage
public import J2.Good.Family
public import J2.Good.Specialize

/-! # Simultaneous dilations of the leading data and the odd row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

theorem resize_ne (hd : d ≠ 0) (hp : p ≠ 0) : Good.dilate d p ≠ 0 := by
  intro he
  apply hp
  ext i
  have hz := congrArg (fun g : K[X] => g.coeff i) he
  rw [coeff_zero]
  simp only [coeff_dilate,coeff_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hd)

theorem resize_one (hd : d ≠ 0) (hp : p ≠ 1) : Good.dilate d p ≠ 1 := by
  have he := resize_ne hd (sub_ne_zero.mpr hp)
  rwa [map_sub,map_one,sub_ne_zero] at he

theorem shifted_resize (d : K) (i : ℕ) (p : K[X]) :
    Good.dilate d (shifted i p) = shifted i (Good.dilate d p) := by
  rw [shifted,map_sub,map_mul,map_mul,dilate_X,map_natCast,shifted,derivative_dilate]
  ring

theorem Range.resize (d : K) (h : Range i n p) : Range i n (Good.dilate d p) := by
  intro j hj
  exact h j (fun he => hj (by rw [coeff_dilate,he,zero_mul]))

theorem Profile.resize (h : Profile f G t u) (hd : d ≠ 0) :
    Profile (Good.dilate d f) (Good.dilate d G) (Good.dilate d t) (Good.dilate d u) := by
  have hs {g : K[X]} (hg : ∀ j, ¬ 3 ∣ j → g.coeff j = 0) (j : ℕ) (hj : ¬ 3 ∣ j) :
      (Good.dilate d g).coeff j = 0 := by rw [coeff_dilate,hg j hj,zero_mul]
  refine ⟨(dilate_degree _ _).trans h.df,(dilate_degree _ _).trans h.dg,
    (dilate_degree _ _).trans h.dt,(dilate_degree _ _).trans h.du,
    by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],
    by simp [coeff_dilate,h.t0],by simp [coeff_dilate,h.u0],
    hs h.fs,hs h.gs,hs h.ts,hs h.us,?_,?_,?_,?_⟩
  · rw [← map_pow,← map_pow]
    exact stretch_agree d h.pair
  · rw [← map_pow]
    exact stretch_agree d h.first
  · rw [← map_pow,← map_pow]
    exact stretch_agree d h.second
  · exact h.live.imp (resize_one hd) (Or.imp (resize_one hd) (Or.imp (resize_one hd) (resize_one hd)))

theorem resize_agree (d : K) (h : GD.Agree n p q) :
    GD.Agree n (Good.dilate d p) (Good.dilate d q) := stretch_agree d h

theorem Layer.resize (h : Layer n f G t u p q r s) (hd : d ≠ 0) :
    Layer n (Good.dilate d f) (Good.dilate d G) (Good.dilate d t) (Good.dilate d u)
      (Good.dilate d p) (Good.dilate d q) (Good.dilate d r) (Good.dilate d s) := by
  refine ⟨Range.resize d h.sp,Range.resize d h.sq,(dilate_degree _ _).trans h.dr,
    (dilate_degree _ _).trans h.ds,fun he => ?_,fun he => ?_,?_,?_,?_,?_⟩
  · rw [coeff_dilate,h.cleanP he,zero_mul]
  · rw [coeff_dilate,h.cleanQ he,zero_mul]
  · simpa only [variation,map_zero,map_sub,map_add,map_mul,map_ofNat,map_natCast,shifted_resize]
      using congrArg (Good.dilate d) h.jac
  · simpa only [map_mul,map_pow,map_ofNat] using resize_agree d h.first
  · simpa only [map_mul,map_pow,map_ofNat] using resize_agree d h.second
  · exact h.live.imp (resize_ne hd) (Or.imp (resize_ne hd) (Or.imp (resize_ne hd) (resize_ne hd)))

theorem Layer.scale (h : Layer n f G t u p q r s) (ha : a ≠ 0) :
    Layer n f G t u (C a*p) (C a*q) (C a*r) (C a*s) := by
  have hs {i : ℕ} {p : K[X]} (g : Range i n p) : Range i n (C a*p) := by
    intro j hj
    exact g j fun he => hj (by rw [coeff_C_mul,he,mul_zero])
  have hn {p : K[X]} (g : p ≠ 0) : C a*p ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) g
  refine ⟨hs h.sp,hs h.sq,by rw [natDegree_C_mul ha]; exact h.dr,
    by rw [natDegree_C_mul ha]; exact h.ds,fun he => ?_,fun he => ?_,?_,?_,?_,?_⟩
  · rw [coeff_C_mul,h.cleanP he,mul_zero]
  · rw [coeff_C_mul,h.cleanQ he,mul_zero]
  · have he := h.jac
    simp only [variation,shifted,derivative_C_mul] at he ⊢
    linear_combination C a*he
  · rw [mul_left_comm (5*t^4)]
    exact (GD.Agree.refl _).mul h.first
  · rw [mul_left_comm (5*u^4),mul_left_comm (2*f)]
    exact (GD.Agree.refl _).mul h.second
  · exact h.live.imp hn (Or.imp hn (Or.imp hn hn))

end J2.ThreeEightyFour.Quintic
