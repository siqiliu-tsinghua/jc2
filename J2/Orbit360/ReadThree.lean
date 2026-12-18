module

public import J2.Orbit360.Three
public import J2.Orbit360.FieldCases

/-! # Evaluation of the three moments at the cubic sites -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

open ClockReduction Board Fibre
open scoped Classical
variable {K ι : Type*} [Field K] {V : Finset ι} {i j k : ι}
    {Y v : ι → K} {z y : K} {n : ℕ}

theorem normalized_coeff (h : sites V Y = cubic K) [CharP K 19] :
    let F := factors V fun i => (Y i)⁻¹
    F.coeff 1 = 16 ∧ F.coeff 2 = 9 ∧ F.coeff 3 = 14 ∧ F.coeff 4 = 0 := by
  dsimp only
  rw [normalized_cubic h]
  norm_num [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_one]

theorem moment_three {a b c : K}
    (hs : V = {i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Y i ≠ 0) (hj : Y j ≠ 0) (hk : Y k ≠ 0)
    (ha : bary V Y i = a*(Y i)^n) (hb : bary V Y j = b*(Y j)^n)
    (hc : bary V Y k = c*(Y k)^n) (v : ι → K) :
    moment V (fun i => (Y i)⁻¹) (bary V Y) v n = a*v i+b*v j+c*v k := by
  have he (x y c : K) (hx : x ≠ 0) : c*x^n*y*(x⁻¹)^n = c*y := by
    rw [mul_right_comm _ y, mul_assoc c,← mul_pow,mul_inv_cancel₀ hx,one_pow,mul_one]
  subst V
  rw [moment,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton,ha,hb,hc,he _ _ _ hi,he _ _ _ hj,he _ _ _ hk,add_assoc]

variable [CharP K 19]

theorem bary_three (hs : V = {i,j,k}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy : cycle (Y i) = 0) (hj : Y j = Axis.other (Y i)) (hk : Y k = Axis.last (Y i)) :
    bary V Y i = k00 (Y i) ∧ bary V Y j = k01 (Y i) ∧ bary V Y k = k02 (Y i) := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := Axis.conjugates hy
  subst V
  simp only [bary,Finset.erase_insert (by simp [hij,hik] : i ∉ ({j,k} : Finset ι)),
    Finset.erase_insert_of_ne hij,Finset.erase_insert (by simp [hjk] : j ∉ ({k} : Finset ι)),
    Finset.erase_insert_of_ne hik,Finset.erase_insert_of_ne hjk,Finset.erase_singleton]
  simp [hij,hik,hjk,hj,hk]
  refine ⟨?_,?_,?_⟩
  · exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h₁.symm) (sub_ne_zero.mpr h₂.symm))).mpr
      (Axis.mass0 hy)
  · exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₃.symm))).mpr
      (Axis.mass1 hy)
  exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h₂) (sub_ne_zero.mpr h₃))).mpr
    (Axis.mass2 hy)

theorem Failure.triple (h : Failure V Y v z) (hs : sites V Y = cubic K) (hv : V.card = 3) :
    False := by
  obtain ⟨i,j,k,hV,hij,hik,hjk,hy,hj,hk⟩ := coordinates hs hv
  obtain ⟨a,b,c⟩ := bary_three hV hij hik hjk hy hj hk
  have hu := h.cubes i (by simp [hV])
  have hw := h.cubes j (by simp [hV])
  have hx := h.cubes k (by simp [hV])
  rw [a] at hu
  rw [b] at hw
  rw [c] at hx
  refine no_triple h.root hy hu hw hx ?_
  have hz := h.relation
  dsimp only at hz
  obtain ⟨ha,hb,hc,hd⟩ := normalized_coeff hs
  obtain ⟨h₁,h₂,_⟩ := Axis.conjugates hy
  rw [← hj] at h₁
  rw [← hk] at h₂
  have hi' := cycle_nonzero hy
  have hj' := cycle_nonzero h₁
  have hk' := cycle_nonzero h₂
  obtain ⟨p₂,p₃,p₄⟩ := Axis.moments0 hy
  obtain ⟨q₂,q₃,q₄⟩ := Axis.moments1 hy
  obtain ⟨r₂,r₃,r₄⟩ := Axis.moments2 hy
  rw [← hj] at q₂ q₃ q₄
  rw [← hk] at r₂ r₃ r₄
  rw [ha,hb,hc,hd,
    moment_three hV hij hik hjk hi' hj' hk' (a.trans p₂) (b.trans q₂) (c.trans r₂),
    moment_three hV hij hik hjk hi' hj' hk' (a.trans p₃) (b.trans q₃) (c.trans r₃),
    moment_three hV hij hik hjk hi' hj' hk' (a.trans p₄) (b.trans q₄) (c.trans r₄)] at hz
  exact hz

theorem Failure.single (h : Failure {i} Y v z) (hi : Y i = 1) : False := by
  have hu := h.cubes i (Finset.mem_singleton_self _)
  simp [bary] at hu
  apply no_single h.root hu
  have he := h.relation
  simpa [factors,moment,bary,hi,coeff_sub,coeff_one,coeff_X] using he

end J2.Orbit360
