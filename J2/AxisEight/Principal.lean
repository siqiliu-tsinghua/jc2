module

public import J2.AxisEight.Ratio

/-! # Simple principal parts and their sum at infinity -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- The principal part of f/d at z is c/(X-z). This divisibility
also makes sense at an ordinary point, where it forces c = 0. -/
def Principal (d f : K[X]) (z c : K) : Prop :=
  (X-C z)^(d.rootMultiplicity z+1) ∣ (X-C z)*f-C c*d

theorem principal_exists (hd : d ≠ 0) (hf : (X-C z)^(d.rootMultiplicity z-1) ∣ f) :
    ∃ c, Principal d f z c := by
  by_cases hn : d.rootMultiplicity z = 0
  · exact ⟨0,by simp [Principal,hn]⟩
  obtain ⟨r,hr,hr'⟩ := order_factor hd z
  obtain ⟨s,hs⟩ := hf
  let c := s.eval z/r.eval z
  have he : X-C z ∣ s-C c*r := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ hr',sub_self]
  refine ⟨c,?_⟩
  have ht : (X-C z)*f = (X-C z)^d.rootMultiplicity z*s := by
    rw [hs,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  unfold Principal
  rw [ht,pow_succ]
  convert mul_dvd_mul_left ((X-C z)^d.rootMultiplicity z) he using 1
  rw [mul_sub,mul_left_comm _ (C c),← hr]

theorem Principal.away (h : Principal d f z c) (hd : d.eval z ≠ 0) : c = 0 := by
  have ht : X-C z ∣ (X-C z)*f-C c*d := (dvd_pow_self _ (Nat.succ_ne_zero _)).trans h
  rw [dvd_iff_isRoot,IsRoot] at ht
  simpa [hd] using ht

/-- Changing the presentation of the same rational function preserves
the principal part even when the orders of the denominators differ. -/
theorem Principal.transfer {e' : K[X]} (h : Principal d f z c) (hd : d ≠ 0)
    (hh : f*e' = g*d) : Principal e' g z c := by
  have ht : (X-C z)^(d.rootMultiplicity z+1+e'.rootMultiplicity z) ∣
      ((X-C z)*g-C c*e')*d := by
    rw [pow_add,show ((X-C z)*g-C c*e')*d = ((X-C z)*f-C c*d)*e' by
      linear_combination -(X-C z)*hh]
    exact mul_dvd_mul h (pow_rootMultiplicity_dvd _ _)
  unfold Principal
  by_cases hu : (X-C z)*g-C c*e' = 0
  · rw [hu];exact dvd_zero _
  rw [← le_rootMultiplicity_iff (mul_ne_zero hu hd),rootMultiplicity_mul (mul_ne_zero hu hd)] at ht
  rw [← le_rootMultiplicity_iff hu]
  omega

/-- The cofactor of X-z can be used to subtract c/(X-z). -/
theorem Principal.subtract (h : Principal d f z c) (hr : d = (X-C z)*r) :
    (X-C z)^d.rootMultiplicity z ∣ f-C c*r := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,mul_left_cancel₀ (X_sub_C_ne_zero z) ?_⟩
  rw [pow_succ'] at hq
  rw [mul_sub,mul_left_comm _ (C c),← hr,hq,mul_assoc]

theorem cofactor_order (hd : d ≠ 0) (hr : d = (X-C w)*r) (hzw : z ≠ w) :
    (X-C z)^d.rootMultiplicity z ∣ r := by
  have hn := right_ne_zero_of_mul (show (X-C w)*r ≠ 0 from hr ▸ hd)
  have he := rootMultiplicity_eq_zero (show ¬ IsRoot (X-C w) z by
    simpa [IsRoot,sub_eq_zero] using hzw)
  have ht := congrArg (rootMultiplicity z) hr
  rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),he,zero_add] at ht
  rw [ht]
  exact pow_rootMultiplicity_dvd _ _

theorem cofactor_top (hd : d ≠ 0) (hn : d.natDegree = n+1) (hr : d = (X-C z)*r) :
    r.natDegree = n ∧ r.coeff n = d.leadingCoeff := by
  have hr' := right_ne_zero_of_mul (show (X-C z)*r ≠ 0 from hr ▸ hd)
  rw [hr,natDegree_mul (X_sub_C_ne_zero _) hr',natDegree_X_sub_C] at hn
  have ht : r.natDegree = n := by omega
  refine ⟨ht,?_⟩
  rw [hr,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul,← ht,coeff_natDegree]

variable {S : Finset K} {R' : K → K[X]} {c' : K → K}

theorem subtract_sum [IsAlgClosed K] (hd : d ≠ 0)
    (hz : ∀ z, z ∈ S ↔ d.eval z = 0) (hr : ∀ z ∈ S, d = (X-C z)*R' z)
    (hc : ∀ z ∈ S, Principal d f z (c' z)) :
    d ∣ f-∑ z ∈ S, C (c' z)*R' z := by
  classical
  by_cases he : f-∑ z ∈ S, C (c' z)*R' z = 0
  · rw [he];exact dvd_zero _
  apply GD.dvd_of_orders hd
  intro z
  by_cases hu : z ∈ S
  · rw [le_rootMultiplicity_iff he,← Finset.add_sum_erase _ _ hu,← sub_sub]
    refine dvd_sub ((hc z hu).subtract (hr z hu)) (Finset.dvd_sum ?_)
    intro w hw
    obtain ⟨hwz,hw'⟩ := Finset.mem_erase.mp hw
    exact dvd_mul_of_dvd_right (cofactor_order hd (hr w hw') (Ne.symm hwz)) _
  rw [rootMultiplicity_eq_zero (show ¬ d.IsRoot z from mt (hz z).mpr hu)]
  exact Nat.zero_le _

/-- The coefficient at infinity equals the sum of the finite simple
residues. Each root occurs once, including for a nonsquarefree denominator. -/
theorem principal_sum [IsAlgClosed K] (hn : d.natDegree = n+1) (hf : f.natDegree ≤ n)
    (hz : ∀ z, z ∈ S ↔ d.eval z = 0) (hc : ∀ z ∈ S, Principal d f z (c' z)) :
    f.coeff n = (∑ z ∈ S, c' z)*d.leadingCoeff := by
  classical
  have hd := ne_zero_of_natDegree_gt (show 0 < d.natDegree by omega)
  have hr (z : K) (h : z ∈ S) : ∃ r : K[X], d = (X-C z)*r :=
    dvd_iff_isRoot.mpr ((hz z).mp h)
  choose! R' hR using hr
  have he : f = ∑ z ∈ S, C (c' z)*R' z := by
    apply sub_eq_zero.mp
    by_contra ht
    have hl := natDegree_le_of_dvd (subtract_sum hd hz hR hc) ht
    have hu : (f-∑ z ∈ S, C (c' z)*R' z).natDegree ≤ n := by
      refine (natDegree_sub_le ..).trans (max_le hf (natDegree_sum_le_of_forall_le _ _ ?_))
      intro z h
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add,(cofactor_top hd hn (hR z h)).1]
    omega
  rw [he,finsetSum_coeff,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z h
  rw [coeff_C_mul,(cofactor_top hd hn (hR z h)).2]

end J2.AxisEight
