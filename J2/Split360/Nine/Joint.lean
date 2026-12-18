module

public import J2.Split360.Nine.Budget
public import J2.Split360.Joint
public import J2.Poles.OuterClock

/-! # Multiplicity constraints before the full reverse width -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Minors

structure Joint (P Q : Plane K) : Prop where
  left : Starts P 36
  jacobian : ∃ J : K, J ≠ 0 ∧ localJac 360 216 Q P = x K^574*MvPolynomial.C J
  sharp : ∃ B M i, Minors.Table Q (P^2) B 60 2400 1 M ∧ border B = X^60 ∧
    (principal M 2).det.coeff i ≠ 0 ∧ i ≤ 168

theorem Board.joint (h : Board P Q T b u v J) : Joint (atInfinity 216 P) (atInfinity 360 Q) := by
  have hs := h.horizontal
  obtain ⟨a,ha,hA⟩ := ExtraOctuple.mono hs.left hs.data.left (one_ne_zero : (1:K) ≠ 0)
  obtain ⟨c,hc,hC⟩ := ExtraOctuple.mono hs.right hs.data.right (one_ne_zero : (1:K) ≠ 0)
  rw [map_one,one_mul] at hA hC
  refine ⟨⟨by rw [hA]; exact mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero),?_⟩,
    ?_,?_⟩
  · rw [hA,← row_order_zero,rootMultiplicity_mul
      (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)),rootMultiplicity_C,
      zero_add,row_order_zero,natTrailingDegree_X_pow]
  · obtain ⟨w,hw,hj⟩ := hs.minimal.keller.swap
    have hp : Bound (dir 1 1) P ↑(216:ℕ) := total_bound hs.data.left
    have hq : Bound (dir 1 1) Q ↑(360:ℕ) := total_bound hs.data.right
    have hm : mixed 1 (-1) = dir 1 1 := by funext i;fin_cases i <;> rfl
    rw [← hm] at hp hq
    have hz := column_source hq hp hj
    rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hm,mul_comm (MvPolynomial.C w)] at hz
    exact ⟨w,hw,hz⟩
  obtain ⟨B,M,i,t,⟨w,hw,hb⟩,hi,hl⟩ := h.sharp
  obtain ⟨_,tr,_⟩ := t 0 (by decide)
  change border (atInfinity 360 Q) = C c*X^60 at hC
  rw [hC] at hb
  have he := congrArg leadingCoeff hb
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    tr.monic.border_monic.leadingCoeff,(monic_X_pow _).leadingCoeff,mul_one,mul_one] at he
  rw [he] at hb
  exact ⟨B,M,i,t,(mul_left_cancel₀ (C_ne_zero.mpr hw) hb).symm,hi,hl⟩

namespace Joint
variable (h : Joint P Q)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem move (ha : 0 < i) (z : K) :
    Joint (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) := by
  have hy : border (shiftY i z) = X := by simp [shiftY,ha.ne']
  refine ⟨h.left.shift hy,?_,?_⟩
  · obtain ⟨J,hJ,hj⟩ := h.jacobian
    refine ⟨J,hJ,?_⟩
    rw [localJac_subst_y,hj];simp [shiftY,y]
  obtain ⟨B,M,j,t,hb,hi,hl⟩ := h.sharp
  obtain ⟨L,ht,he⟩ := RationalMinors.shift t (by decide) (C z*X^i)
  have hg : translateY (C z*X^i) = subst (x K) (shiftY i z) := by simp [translateY,shiftY]
  rw [hg,map_pow] at ht
  exact ⟨_,_,_,ht,by simp [border_subst,hy,hb],by rw [he 2 (by decide) (by decide)]; exact hi,hl⟩

omit [CharZero K] [IsAlgClosed K] in
theorem starts : Starts Q 60 := by
  obtain ⟨B,M,i,t,hb,_⟩ := h.sharp
  obtain ⟨R,hR,_⟩ := t 0 (by decide)
  exact hR.starts (by decide) hb (by decide)

theorem divides (ha : 0 < i) (hb : 0 < j) (hl : i*60 < j*360)
    (hw : Bound (inward i j) Q (-((i:ℤ)*60))) (z : K) :
    30 ∣ (col (front Q 60 i j)).rootMultiplicity z := by
  obtain ⟨B,M,n,t,hB,hi,hi'⟩ := h.sharp
  obtain ⟨J,hJ,hj⟩ := h.jacobian
  have hr : Moment.Ratio Q (P^2) 360 432 2 :=
    ((show Moment.Order Q P 360 216 2 from ⟨_,hj⟩).power 2).as_ratio
  have hh : 60 ∣ 2*(col (front Q 60 i j)).rootMultiplicity z :=
    t.allocation_at (by decide) hB hr (by decide) (by omega)
      (I := (Fin.val : Fin 2 → ℕ)) (J := Fin.val) (fun r => by omega) (fun r => by omega)
      hi (by omega) ha hb hl hw z
  omega

omit [CharZero K] [IsAlgClosed K] h in
private theorem arithmetic (ha : 0 < i) (hb : 0 < j) (hc : i*60 < j*360)
    (hd : j ≤ 2) (hs : 2*j < i)
    (hv : ((j:ℤ)*360-i*60) ∣ (i-2*(j:ℤ))*30) : False := by
  have hel : i ≤ 11 := by omega
  interval_cases j <;> interval_cases i <;> omega

theorem full (ha : 0 < i) (hb : 0 < j) (hl : i*60 < j*360)
    (hc : i.Coprime j)
    (hw : Bound (inward i j) Q (-((i:ℤ)*60)))
    (hs : Split Q Q (front Q 60 i j) 1 1 60 i j) :
    ∃ z : K, (col (front Q 60 i j)).rootMultiplicity z = 60 := by
  by_contra! hp
  have hd := hs.degree hb
  obtain ⟨z,hz,hm⟩ := nonzero_order (hs.col_ne hb)
    (lt_of_le_of_ne (order_le_degree _ _) (by rw [hd]; exact hp _))
  have h₁ := ((hs.column_gaps hc).order_bound hz).trans_eq hd
  have h₂ := Nat.le_of_dvd hm (h.divides ha hb hl hw z)
  have hj' := Nat.mul_le_mul_left j h₂
  have h₃ : j ≤ 2 := by omega
  obtain ⟨J,hJ,hj⟩ := h.jacobian
  have hq := (MomentLimit.joint_front_at h.starts h.left (by decide)
    (d := 6) (E := 360) (F := 216) (n := 574) rfl rfl (by decide) hj
    (by simpa using hJ) ha hb hl hw).1
  rw [mul_comm] at hj
  have hu := inward_source hw hq hj
  let E := j*360-i*60
  let F := j*216-i*36
  let n := (-(i:ℤ)*60+ -(i:ℤ)*36+i+j*574).toNat
  have he : (j:ℤ)*360+ -(i*60:ℤ)=↑E := by dsimp [E];omega
  have hf : (j:ℤ)*216+ -(i*36:ℤ)=↑F := by dsimp [F];omega
  have hn : -(i*60:ℤ)+ -(i*36:ℤ)+i+j*574=↑n := by dsimp [n];omega
  norm_num only [Nat.cast_ofNat] at hu
  rw [he,hf,hn,Int.toNat_natCast] at hu
  have ht : border (reindex (inward i j) (-((i:ℤ)*60)) 1 Q) = col (front Q 60 i j) :=
    hw.border_reindex 1
  have hy := outer_alternative (by rw [ht,hd];decide) hu
    (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hJ) (by omega)
    (by rw [ht,hd];omega) (by rw [ht,hd];exact hp)
  obtain ⟨ha',w,hw',hw''⟩ := hy
  rw [ht] at hw' hw''
  have hw₁ := h.divides ha hb hl hw w
  have hw₂ := (order_le_degree _ w).trans_eq hd
  have hw₃ := hp w
  rw [show (col (front Q 60 i j)).rootMultiplicity w = 30 by omega] at hw''
  apply arithmetic ha hb hl h₃ (by omega)
  convert hw'' using 2 <;> omega

end Joint

end J2.Split360.Nine
