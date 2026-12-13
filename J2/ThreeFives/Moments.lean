module

public import J2.ThreeFives.Arc
public import J2.TwoRoots.Degree

/-! # Clearing the pole at the original axis after reflecting each row -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial Cover TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K} {n m : ℕ}
    {b : K} {A B D F G : Polynomial K}

theorem component_bound (h : Bound (axis 1) P n) (i : ℕ) : (coeffX P i).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,entry]
  by_contra hn
  have hh := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_axis,idx_right] at hh
  omega

theorem Rect.unbent (h : Rect P e d) : Bound (axis 1) (unbend d P) (↑(e*3:ℕ)) :=
  h.width.subst (bound_x _ _) (bound_shiftY (by simp [axis]) _)

theorem reflected_at (hf : F.natDegree ≤ n) (v : RatPlane K) :
    embed K (along (reflect n F)) =
      X₀ K^n*atPair (base K) v (X₀ K)⁻¹ (vertical F) := by
  refine induction_with_natDegree_le (fun f => embed K (along (reflect n f)) =
    X₀ K^n*atPair (base K) v (X₀ K)⁻¹ (vertical f)) _ ?_ ?_ ?_ F hf
  · simp
  · intro i r _ hi
    have hx : X₀ K ≠ 0 := sx_ne K
    have he : X₀ K^(n-i)*X₀ K^i = X₀ K^n := by rw [← pow_add,Nat.sub_add_cancel hi]
    rw [reflect_C_mul_X_pow,revAt_le hi,← he]
    simp only [map_mul,map_pow,along_C,along_X,vertical_C,vertical_X,at_C,at_y]
    rw [inv_pow,← mul_assoc, mul_right_comm (X₀ K^(n-i)) (X₀ K^i)]
    simp only [base,X₀,RingHom.comp_apply] at hx ⊢
    field_simp
  · intros
    simp [*,mul_add]

def revLayer (P : Plane K) (e i : ℕ) := reflect (e*3) (coeffX P i)

def trial (P : Plane K) (e : ℕ) (L b : K) :=
  ∑ i ∈ Finset.range (e+1), along (revLayer P e i)*arc L b^(e-i)

theorem trial_at (hl : L ≠ 0) (b : K) (hp : Bound (axis 0) P e)
    (hp' : Bound (axis 1) P (↑(e*3:ℕ))) :
    embed K (trial P e L b) = X₀ K^(e*3)*(embed K (arc L b)^e*
      atPair (base K) (embed K (arc L b))⁻¹ (X₀ K)⁻¹ P) := by
  conv_rhs => arg 2; arg 2; arg 2; rw [hp.expand_x]
  rw [trial,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := arc_ne hl b
  have he : embed K (arc L b)^(e-i)*embed K (arc L b)^i = embed K (arc L b)^e := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [map_mul,revLayer,reflected_at (component_bound hp' _) (embed K (arc L b))⁻¹,
    map_pow,map_mul,map_pow,at_x,inv_pow,← he]
  field_simp

theorem Trace.clear (ht : Trace P e L b d) (h : Rect P e d) (hl : L ≠ 0) :
    x K^(e*3) ∣ trial (unbend d P) e L b := by
  obtain ⟨_,h₀⟩ := ht
  have hh := trial_at hl b h.height h.unbent
  obtain ⟨Q,hq⟩ := h₀.integral hh
  exact ⟨Q,inj K (by rw [map_mul,map_pow,hq,hh])⟩

def alpha (L b : K) : Polynomial K := C (-L)*X+C b*X^2

theorem slice_fin {ι : Type*} (s : Finset ι) (g : ι → Plane K) (j : ℕ) :
    slice (∑ i ∈ s, g i) j = ∑ i ∈ s, slice (g i) j := by simp [slice,stripe]

theorem arc_slice (L b : K) (n j : ℕ) :
    slice (arc L b^n) j = X^(3*j)*((↑(n.choose j):Polynomial K)*alpha L b^(n-j)) := by
  have he : arc L b = x K^3*y K+along (alpha L b) := by
    simp [arc,alpha,unit]
    ring
  rw [he,add_pow,slice_fin]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · rw [mul_comm _ (↑(n.choose j):Plane K),slice_nat,mul_comm _ (along _ ^ _),
        ← map_pow,slice_along_mul,mul_pow,← pow_mul,slice_x_pow_mul,
        slice_y_pow,ite_eq_left rfl]
      ring
    intro i _ hi
    rw [mul_comm _ (↑(n.choose i):Plane K),slice_nat,mul_comm _ (along _ ^ _),
      ← map_pow,slice_along_mul,mul_pow,← pow_mul,slice_x_pow_mul,
      slice_y_pow,ite_eq_right hi,mul_zero,mul_zero,mul_zero]
  rw [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  rw [mul_comm _ (↑(n.choose i):Plane K),slice_nat,mul_comm _ (along _ ^ _),
    ← map_pow,slice_along_mul,mul_pow,← pow_mul,slice_x_pow_mul,
    slice_y_pow,ite_eq_right (by omega : i ≠ j),mul_zero,mul_zero,mul_zero]

theorem moment {j : ℕ} (hj : j ≤ e) (hc : x K^(e*3) ∣ trial P e L b) :
    X^(3*j) ∣ ∑ i ∈ Finset.range (j+1),
      revLayer P e i * ((↑((e-i).choose (e-j)):Polynomial K)*alpha L b^(j-i)) := by
  obtain ⟨Q,hq⟩ := hc
  have ht := congrArg (fun U => slice U (e-j)) hq
  change slice (trial P e L b) (e-j) = _ at ht
  rw [trial,slice_fin,slice_x_pow_mul] at ht
  refine ⟨slice Q (e-j),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (3*(e-j)) (X_ne_zero (R := K)))
  rw [← mul_assoc,← pow_add,show 3*(e-j)+3*j = e*3 by omega,← ht,Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : j+1 ≤ e+1)) (by
    intro i he hi
    rw [Finset.mem_range] at hi he
    rw [slice_along_mul,arc_slice,Nat.choose_eq_zero_of_lt (by omega : e-i < e-j),
      Nat.cast_zero,zero_mul,mul_zero,mul_zero])]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := Finset.mem_range.mp hi
  rw [slice_along_mul,arc_slice,show e-i-(e-j) = j-i by omega]
  ring

structure Moments (e : ℕ) (L b : K) (A B D : Polynomial K) : Prop where
  mean : X^3 ∣ A*((e:Polynomial K)*alpha L b)+B
  variance : X^6 ∣ 2*(e:Polynomial K)*A*D-((e:Polynomial K)-1)*B^2

theorem moments (hc : x K^(e*3) ∣ trial P e L b) (he : 2 ≤ e) :
    Moments e L b (revLayer P e 0) (revLayer P e 1) (revLayer P e 2) := by
  have h₁ := moment (j := 1) (by omega) hc
  have h₂ := moment he hc
  have h₀ : (e-1).choose (e-2) = e-1 := by
    rw [Nat.choose_symm_of_eq_add (show e-1 = e-2+1 by omega),Nat.choose_one_right]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    Nat.sub_self,Nat.choose_symm (show 1 ≤ e by omega),Nat.choose_symm he,h₀,Nat.choose_self,
    Nat.choose_one_right,Nat.cast_one,pow_one,pow_zero,mul_one,
    show 2-1 = (1:ℕ) by decide,Nat.cast_sub (show 1 ≤ e by omega)] at h₁ h₂
  refine ⟨h₁,?_⟩
  have ha : (e:Polynomial K)*(e-1) = ↑(e.choose 2)*(2:Polynomial K) := by
    have h' := Nat.add_one_mul_choose_eq (e-1) 1
    rw [Nat.sub_add_cancel (by omega),Nat.choose_one_right] at h'
    have hv := congrArg (fun n : ℕ => (n:Polynomial K)) h'
    simpa [Nat.cast_sub (show 1 ≤ e by omega)] using hv
  have hh := pow_dvd_pow_of_dvd h₁ 2
  rw [← pow_mul] at hh
  have hs := dvd_sub (dvd_mul_of_dvd_right h₂ (2*(e:Polynomial K)*revLayer P e 0))
    (dvd_mul_of_dvd_right hh ((e:Polynomial K)-1))
  convert hs using 1
  linear_combination revLayer P e 0 ^ 2 * (e:Polynomial K) * alpha L b ^ 2 * ha

theorem Trace.moments (ht : Trace P e L b d) (h : Rect P e d) (hl : L ≠ 0) (he : 2 ≤ e) :
    Moments e L b (revLayer (unbend d P) e 0) (revLayer (unbend d P) e 1)
      (revLayer (unbend d P) e 2) :=
  ThreeFives.moments (ht.clear h hl) he

end J2.ThreeFives
