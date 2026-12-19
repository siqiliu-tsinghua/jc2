module

public import J2.ThreeEightyFour.TwelveMiddle
public import J2.Coefficients.Translation
import J2.GD.Flux.Transport
import J2.CommonRow.Arc

/-! # Comparison of the first two coefficients of the two light arcs -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

structure Arc (P Q : Plane K) (w : K) (p : K[X]) : Prop where
  zero : p.eval 0 = 0
  left : Light.Deep 8 32 (center w (translateY p P))
  right : Light.Deep 8 48 (center w (translateY p Q))

variable {p q A B D : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem arc_shift (p : K[X]) (z w : K) (P : Plane K) :
    center w (translateY p (center z P)) = translateY (p+C (z+w)) P := by
  simp only [center,translateY,subst_subst,subst_x,subst_y,subst_along,subst_C,map_add,along_C]
  congr 2
  ring

theorem get_arc (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity (z+w) = 2) :
    ∃ p : K[X], Arc (center z P) (center z Q) w p := by
  obtain ⟨p,he,hp,hq⟩ := h.index.light_arc (L := 8) (by decide) h.toFace hz (by decide)
    rfl (by decide) (by intro _ _ j _ _ _ _ hj hj' hj'' _ _ _ _; omega)
  exact ⟨p-C (z+w),by rw [eval_sub,he,eval_C,sub_self],
    by rw [arc_shift,sub_add_cancel]; exact hp,by rw [arc_shift,sub_add_cancel]; exact hq⟩

omit [IsAlgClosed K] [CharZero K] in
theorem Arc.first (h : Arc P Q w p) :
    (X-C w)^4 ∣ coeffX P 1+C (p.coeff 1)*derivative (border P) := by
  rw [← translateY_first h.zero]
  apply order_of_center
  intro j hj
  exact under (a := 8) (b := 1) (k := 4) h.left (by omega)

omit [IsAlgClosed K] [CharZero K] in
theorem Arc.second (h : Arc P Q w p) :
    (X-C w)^4 ∣ 2*coeffX P 2 + 2*C (p.coeff 1)*derivative (coeffX P 1) +
      2*C (p.coeff 2)*derivative (border P) +
      C (p.coeff 1)^2*derivative (derivative (border P)) := by
  rw [← translateY_second h.zero]
  apply dvd_mul_of_dvd_right
  apply order_of_center
  intro j hj
  exact under (a := 8) (b := 1) (k := 4) h.left (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem degree_at (h : Level (dir 1 1) P 32) (z : K) (i : ℕ) :
    (coeffX (center z P) i).natDegree ≤ 32-i := by
  rw [coeffX_center,natDegree_comp,natDegree_X_add_C,mul_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have ht := h (idx i j) (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,dir_one] at ht
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem opposite (h : (X-C (-z))^4 ∣ D) : (X-C z)^4 ∣ D.comp (-X) := by
  obtain ⟨B,rfl⟩ := h
  refine ⟨B.comp (-X),?_⟩
  rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp,map_neg]
  ring

def Symmetric (A : K[X]) : Prop := A.comp (-X) = A

omit [CharZero K] [IsAlgClosed K] in
theorem Symmetric.slope (h : Symmetric A) : (derivative A).comp (-X) = -derivative A := by
  unfold Symmetric at h
  have he := congrArg derivative h
  rw [derivative_comp,derivative_neg,derivative_X] at he
  linear_combination -he

omit [IsAlgClosed K] in
theorem short_odd (hz : z ≠ 0) (ha : A = X^24*((X-C z)^4*(X-C (-z))^4)) :
    Symmetric A ∧ (X-C z)^3 ∣ derivative A ∧
    (∀ c : K, (X-C z)^4 ∣ C c*derivative A → c = 0) := by
  let B : K[X] := X^24*(X-C (-z))^4
  have ht : A = (X-C z)^4*B := by rw [ha];unfold B;ring
  have he : derivative A = (X-C z)^3*(4*B+(X-C z)*derivative B) := by
    rw [ht,derivative_mul,derivative_pow,derivative_X_sub_C]
    norm_num [map_ofNat]
    ring
  refine ⟨?_,⟨_,he⟩,?_⟩
  · unfold Symmetric
    rw [ha,mul_comp,mul_comp,pow_comp,pow_comp,pow_comp,sub_comp,sub_comp,X_comp,C_comp,
      C_comp,map_neg]
    ring
  intro c hc
  obtain ⟨R,hr⟩ := hc
  rw [he,mul_left_comm] at hr
  have hh := eval_eq_zero_of_order_lt hr (by decide)
  have hb : B.eval z ≠ 0 := by
    simp only [B,eval_mul,eval_pow,eval_X,eval_sub,eval_C,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (mul_ne_zero (by norm_num) hz))
  simp only [eval_mul,eval_add,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero,eval_ofNat] at hh
  exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (by norm_num) hb)

omit [IsAlgClosed K] [CharZero K] in
theorem low_mirror (ht : Bound (inward 1 1) P (-24))
    (hp : zoom 1 1 P = x K^24*U) (hi : i = 1 ∨ i = 2) (ho : OddGap U (2*i+1)) :
    X^26 ∣ coeffX (P-mirror P) i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_sub,coeff_sub,coeffX_coeff,coeffX_coeff,mirror_entry]
  by_cases he : (i+j)%2 = 1
  · have hz : entry P i j = 0 := by
      by_cases hh : i+j < 24
      · exact under (a := 1) (b := 1) (k := 24) ht (by omega)
      rw [← coeffX_coeff,read_parent hp (n := i+j-24) (by omega),ho _ (by omega) (by omega),
        coeff_zero]
    rw [hz,mul_zero,sub_self]
  rw [(show Even (i+j) from Nat.even_iff.mpr (by omega)).neg_one_pow,one_mul,sub_self]

omit [CharZero K] [IsAlgClosed K] in
theorem mirrored_row (P : Plane K) (i : ℕ) :
    coeffX (mirror P) i = C ((-1:K)^i) * (coeffX P i).comp (-X) := by
  ext j
  rw [coeffX_coeff,mirror_entry,coeff_C_mul,show (-X:K[X]) = C (-1)*X by simp,
    comp_C_mul_X_coeff,coeffX_coeff,pow_add]
  ring

omit [IsAlgClosed K] in
theorem exhaust (hz : z ≠ 0) (hd : D.natDegree ≤ 31)
    (hv : X^26 ∣ D) (he : D.comp (-X) = -C ((-1:K)^i)*D)
    (hw : (X-C z)^3 ∣ D) : D = 0 := by
  have hn : (X-C (-z))^3 ∣ D := by
    obtain ⟨R,hr⟩ := hw
    have ht := congrArg (fun F : K[X] => F.comp (-X)) hr
    rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp] at ht
    refine ⟨C ((-1:K)^i)*R.comp (-X),?_⟩
    have hh : C ((-1:K)^i)*C ((-1:K)^i) = (1:K[X]) := by
      rw [← map_mul,← pow_two,← pow_mul,mul_comm i,pow_mul]
      norm_num
    rw [map_neg]
    linear_combination -C ((-1:K)^i)*ht - D*hh
  have hne : -z ≠ z := by
    intro h
    exact mul_ne_zero (by norm_num : (2:K) ≠ 0) hz (by linear_combination -h)
  have h₀ := three (z := 0) (i := 26) hz (neg_ne_zero.mpr hz) hne
    (by rwa [map_zero,sub_zero]) hw hn
  by_contra h
  have hh := natDegree_le_of_dvd h₀ h
  rw [natDegree_mul ((monic_X_sub_C (0:K)).pow 26).ne_zero
    (((monic_X_sub_C z).pow 3).mul ((monic_X_sub_C (-z)).pow 3)).ne_zero,
    natDegree_mul ((monic_X_sub_C z).pow 3).ne_zero ((monic_X_sub_C (-z)).pow 3).ne_zero] at hh
  simp only [natDegree_pow,natDegree_X_sub_C] at hh
  omega

omit [IsAlgClosed K] in
theorem compare_rows (hz : z ≠ 0) (ha : border P = X^24*((X-C z)^4*(X-C (-z))^4))
    (ht : Bound (inward 1 1) P (-24)) (hp : zoom 1 1 P = x K^24*U)
    (hi : i = 1 ∨ i = 2) (ho : OddGap U (2*i+1)) (hd : (coeffX P i).natDegree ≤ 31)
    (hv : (X-C z)^4 ∣ coeffX (P-mirror P) i + C a*derivative (border P)) :
    coeffX (P-mirror P) i = 0 ∧ a = 0 := by
  obtain ⟨_,hw,hc⟩ := short_odd hz ha
  have hg : (X-C z)^3 ∣ coeffX (P-mirror P) i :=
    (dvd_add_left (dvd_mul_of_dvd_right hw (C a))).mp
      ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans hv)
  have he := exhaust hz (D := coeffX (P-mirror P) i) (by
    rw [coeffX_sub,mirrored_row]
    exact (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le ..).trans
      (by simpa [natDegree_comp] using hd)))) (low_mirror ht hp hi ho) (parity P P i).1 hg
  rw [he,zero_add] at hv
  exact ⟨he,hc _ hv⟩

omit [IsAlgClosed K] [CharZero K] in
theorem symmetric_derivative (h : A.comp (-X) = -A) : Symmetric (derivative A) := by
  have he := congrArg derivative h
  rw [derivative_comp,derivative_neg,derivative_X,derivative_neg] at he
  unfold Symmetric
  linear_combination -he

omit [IsAlgClosed K] in
theorem pair_first (hz : z ≠ 0) (ha : border P = X^24*((X-C z)^4*(X-C (-z))^4))
    (ht : Bound (inward 1 1) P (-24)) (hp : zoom 1 1 P = x K^24*U)
    (ho : OddGap U 3) (hd : (coeffX P 1).natDegree ≤ 31)
    (l : Arc P Q z p) (r : Arc P Q (-z) q) :
    (coeffX P 1).comp (-X) = -(coeffX P 1) ∧ p.coeff 1 = q.coeff 1 := by
  have he := opposite r.first
  rw [add_comp,mul_comp,C_comp,(short_odd hz ha).1.slope] at he
  have hh := dvd_add l.first he
  obtain ⟨hf,hc⟩ := compare_rows hz ha ht hp (.inl rfl) ho hd (a := p.coeff 1-q.coeff 1) (by
    convert hh using 1
    rw [coeffX_sub,mirrored_row,pow_one,map_neg,map_one,map_sub]
    ring)
  rw [coeffX_sub,mirrored_row,pow_one,map_neg,map_one] at hf
  exact ⟨by linear_combination hf,sub_eq_zero.mp hc⟩

omit [IsAlgClosed K] in
theorem pair_second (hz : z ≠ 0) (ha : border P = X^24*((X-C z)^4*(X-C (-z))^4))
    (ht : Bound (inward 1 1) P (-24)) (hp : zoom 1 1 P = x K^24*U)
    (ho : OddGap U 5) (hd : ∀ i, (coeffX P i).natDegree ≤ 32-i)
    (l : Arc P Q z p) (r : Arc P Q (-z) q) :
    p.coeff 1 = q.coeff 1 ∧ p.coeff 2 = -q.coeff 2 := by
  obtain ⟨hg,hh⟩ := pair_first hz ha ht hp (ho.before (by decide)) (hd 1) l r
  have he := opposite r.second
  have hu := (short_odd hz ha).1.slope
  have hv : (derivative (coeffX P 1)).comp (-X) = derivative (coeffX P 1) :=
    symmetric_derivative hg
  have hf : (derivative (derivative (border P))).comp (-X) =
      derivative (derivative (border P)) := symmetric_derivative hu
  simp only [add_comp,mul_comp,pow_comp,C_comp,ofNat_comp,hu,hv,hf,← hh] at he
  have hw := dvd_sub l.second he
  obtain ⟨_,hc⟩ := compare_rows hz ha ht hp (.inr rfl) ho ((hd 2).trans (by decide))
    (a := p.coeff 2+q.coeff 2) (by
      apply (IsUnit.dvd_mul_left (show IsUnit (2:K[X]) by
        rw [← map_ofNat C 2];exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0)).map C)).mp
      convert hw using 1
      rw [coeffX_sub,mirrored_row,map_add]
      norm_num [map_ofNat]
      ring)
  exact ⟨hh,eq_neg_of_add_eq_zero_left hc⟩

end J2.ThreeEightyFour.Twelve
