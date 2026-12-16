module

public import J2.FiveEight.Tests
public import J2.Residue.UnitLeading
public import J2.Residue.Terminal
public import J2.Poles.Translate

/-! # The two physical axis rows have no common critical point and pass four residue tests -/

@[expose] public section
noncomputable section
namespace J2.FiveEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R U V G H : Plane K} {z J v : K}
    {f g A B : K[X]} {p q i j m n k d N : ℕ}

open scoped Classical

/-- The original axis, before translating to the heavy point. -/
def axisRow (P : Plane K) (m : ℕ) := initialCol P 7 1 m

def Test (p q : ℕ) (A B : K[X]) : Prop :=
  ∃ T : K[X], T.degree < ↑(p*10:ℕ) ∧ T.coeff (p*10-1) = 0 ∧ A^p ∣ B^q-T

namespace Mother

variable (h : Mother P Q R f J z)
include h

theorem left_degree : (axisRow P 10).natDegree = 10 := by
  have hs : Starts P 10 := by
    refine ⟨by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero,?_⟩
    rw [← row_order_zero,h.first,order_pow h.monic.ne_zero,h.light]
  exact hs.column_degree (by decide : 0 < 7) (by decide : 0 < 1) h.small

theorem right_degree : (axisRow Q 16).natDegree = 16 := by
  have hs : Starts Q 16 := by
    refine ⟨by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero,?_⟩
    rw [← row_order_zero,h.second,order_pow h.monic.ne_zero,h.light]
  exact hs.column_degree (by decide : 0 < 7) (by decide : 0 < 1) h.large

theorem regular (ha : (axisRow P 10).coeff 1 = 0)
    (hb : (axisRow Q 16).coeff 1 = 0) : False := by
  let U := reindex (inward 7 1) (-70) 1 P
  let V := reindex (inward 7 1) (-112) 1 Q
  have hj : localJac 0 0 U V = MvPolynomial.C J*x K := by
    have he := inward_source h.small h.large h.equation
    norm_num at he
    exact he
  have hj' : MvPolynomial.pderiv 1 U*MvPolynomial.pderiv 0 V-
      MvPolynomial.pderiv 0 U*MvPolynomial.pderiv 1 V = MvPolynomial.C J := by
    apply mul_left_cancel₀ (show x K ≠ 0 from MvPolynomial.X_ne_zero _)
    simp only [localJac,radial,Int.cast_zero] at hj
    linear_combination hj
  have he := congrArg (fun W => (border W).eval 0) hj'
  change (border U).coeff 1 = 0 at ha
  change (border V).coeff 1 = 0 at hb
  simp only [map_sub,map_mul,border_dy,border_C,eval_C,eval_sub,eval_mul] at he
  simp only [← coeff_zero_eq_eval_zero,coeff_derivative,zero_add,ha,hb,zero_mul,mul_zero,sub_zero] at he
  exact h.jn he.symm

variable [CharZero K] [IsAlgClosed K]

theorem test (hp : 0 < p) (hi : 112*q+7 = 70*p+i)
    (ht : 4*i+11*(p*25-1) < 11*(2+q*40))
    (hN : 11*(p*25)+11*(2+q*40) ≤ 4*N) (hn : i < N)
    (hl : 7*(p*10)+(7*(q*16)+1) ≤ N) :
    Test p q (axisRow P 10) (axisRow Q 16) := by
  obtain ⟨U,V,t⟩ := h.lower
  obtain ⟨G,hg,hv⟩ := t.test h.zn hp hi ht hN hn
  have hz : (border G).eval 0 ≠ 0 := by simp [hg,h.zn]
  have hw : Vanishes (center 0 (P^p)) (center 0 (G*Q^q)) (p*10) N i := by
    simpa [Vanishes,center] using hv
  have hP : Bound (inward (↑(7:ℕ)) (↑(1:ℕ))) P (-((↑(7:ℕ):ℤ)*↑(10:ℕ))) := h.small
  have hd : (initialCol (P^p) 7 1 (p*10)).natDegree = p*10 := by
    rw [hP.initial_power,natDegree_pow]
    exact congrArg (p*·) h.left_degree
  have hh := hw.unit_leading hz (by omega) (by decide : 0 < 7) (by decide : 0 < 1)
    (by simpa [center] using hP.inward_power p) (n := 16) (by simpa [center] using h.large)
    (by omega) (by omega) (by simpa [center] using hd)
  simpa only [center,map_zero,add_zero,subst_id,hP.initial_power,Test,axisRow] using hh

omit h [IsAlgClosed K] in
private theorem center_axis (hd : A.natDegree = 10) :
    ∃ a : K, (A.comp (X+C a)).coeff 9 = 0 := by
  have hc : A.coeff 10 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he; rw [he,natDegree_zero] at hd; omega)
  let a := -A.coeff 9/(10*A.coeff 10)
  refine ⟨a,?_⟩
  have he : 10*A.coeff 10*a = -A.coeff 9 := mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) hc)
  rw [A.as_sum_range_C_mul_X_pow' (by omega : A.natDegree < 11)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,add_comp,zero_comp,mul_comp,
    C_comp,pow_comp,X_comp,coeff_add,coeff_zero,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  linear_combination he

omit [IsAlgClosed K] in
theorem normalized : ∃ U V W, Mother U V W f J z ∧ (axisRow U 10).coeff 9 = 0 := by
  obtain ⟨a,ha⟩ := center_axis h.left_degree
  obtain ⟨hp,he⟩ := shiftY_front (a := 7) (k := 10) h.small a
  have hq := (shiftY_front (a := 7) (k := 16) h.large a).1
  refine ⟨_,_,_,⟨h.shear (by decide : 0 < 7) (by decide) a,h.zn,h.light,h.heavy,hp,hq⟩,?_⟩
  have ht : Bound (inward (↑(7:ℕ)) 1) P (-((↑(7:ℕ):ℤ)*↑(10:ℕ))) := h.small
  have hj : axisRow (subst (x K) (shiftY 7 a) P) 10 = (axisRow P 10).comp (X+C a) := by
    unfold axisRow initialCol
    rw [Nat.cast_one,hp.border_reindex,ht.border_reindex]
    change col (front _ 10 7 1) = (col (front P 10 7 1)).comp _
    rw [he,col_subst]
    simp [shiftY]
  rw [hj,ha]

theorem four :
    Test 3 2 (axisRow P 10) (axisRow Q 16) ∧ Test 6 4 (axisRow P 10) (axisRow Q 16) ∧
    Test 1 1 (axisRow P 10) (axisRow Q 16) ∧ Test 4 3 (axisRow P 10) (axisRow Q 16) := by
  exact ⟨h.test (i := 21) (N := 1024) (by decide) rfl (by decide) (by decide) (by decide) (by decide),
    h.test (i := 35) (N := 1024) (by decide) rfl (by decide) (by decide) (by decide) (by decide),
    h.test (i := 49) (N := 1024) (by decide) rfl (by decide) (by decide) (by decide) (by decide),
    h.test (i := 63) (N := 1024) (by decide) rfl (by decide) (by decide) (by decide) (by decide)⟩

end Mother

end J2.FiveEight
