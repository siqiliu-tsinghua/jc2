module

public import J2.TripleSpectrum.Data
public import J2.MomentLimit.Proportion
public import J2.GD.Flux.Transport
public import J2.Twin.Rows

/-! # Simultaneous regularity of the three simple charts -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

variable [CharZero K] [IsAlgClosed K]

/-- At a simple common root, a split before depth one would
have a single full root, hence an integral positive slope. -/
theorem unit_width (hp : Starts P r) (hq : Starts Q s) (hr : 0 < r)
    (hc : r.Coprime s) (hh : r+s ≤ n)
    (hj : localJac r s P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0) :
    Bound (inward 1 1) P (-↑r) := by
  obtain ⟨a,b,ha,hb,hl,hw,ht⟩ := slope hp hr hr
  rcases hl.eq_or_lt with he|hl
  · have hu : a = b := Nat.mul_right_cancel hr he
    simpa using weaken (u := 1) (v := 1) hw hb (by omega)
  obtain ⟨hco,hwide⟩ := ht hl
  have hh' := MomentLimit.joint_front_at hp hq hr (d := 1) (one_mul _).symm
    (one_mul _).symm (by omega) (hj.trans (mul_comm _ _)) (by simpa using hn)
    ha hb hl hw
  have hd : (col (front P r a b)).natDegree = r := by
    rw [← show border (reindex (inward a b) (-((a:ℤ)*r)) 1 P) = col (front P r a b)
      from hw.border_reindex 1]
    exact hp.column_degree ha hb hw
  have hne := ne_zero_of_natDegree_gt (hr.trans_eq hd.symm)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root _ (by
    rw [degree_eq_natDegree hne,hd]; simp [hr.ne'])
  have hk := (rootMultiplicity_pos hne).mpr hv
  have hdv := hc.dvd_of_dvd_mul_left (show r ∣ s*(col (front P r a b)).rootMultiplicity v
    by rw [hh'.2 v]; exact dvd_mul_right _ _)
  have ho := Nat.le_antisymm ((order_le_degree _ v).trans_eq hd) (Nat.le_of_dvd hk hdv)
  have hb' := integer_of_full hp hr ha hb hco hwide hw (z := v)
    (by rw [hw.border_reindex]; exact ho)
  have := Nat.lt_of_mul_lt_mul_right hl
  omega

theorem Frame.width (h : Frame A B z J) (ht : (cubic z).IsRoot u) :
    Bound (inward 1 1) (center u A) (-3) ∧ Bound (inward 1 1) (center u B) (-5) := by
  have hn := (monic z).ne_zero
  have ha : Starts (center u A) 3 := row_center_starts (by rw [h.first]; exact pow_ne_zero _ hn)
    (by rw [h.first,order_pow hn,at_root h.zn ht])
  have hb : Starts (center u B) 5 := row_center_starts (by rw [h.second]; exact pow_ne_zero _ hn)
    (by rw [h.second,order_pow hn,at_root h.zn ht])
  have hj : localJac 3 5 (center u A) (center u B) = MvPolynomial.C J*x K^9 := by
    rw [center,localJac_subst_y,h.source]
    simp [y]
  refine ⟨unit_width ha hb (by decide) (by decide) (by decide) hj h.jn,
    unit_width hb ha (by decide) (by decide) (n := 9) (by decide) ?_ (neg_ne_zero.mpr h.jn)⟩
  rw [localJac_swap,map_neg,neg_mul]
  exact congrArg Neg.neg hj

theorem divides (h : ∀ u, (cubic z).IsRoot u → Bound (inward 1 1) (center u P) (-↑r))
    (hz : z ≠ 0) (i : ℕ) : cubic z^(r-i) ∣ coeffX P i := by
  classical
  by_cases hn : coeffX P i = 0
  · rw [hn]; exact dvd_zero _
  rw [(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero _ (monic z).ne_zero) hn,
    Multiset.le_iff_count]
  intro u
  rw [count_roots,count_roots,order_pow (monic z).ne_zero]
  by_cases hu : (cubic z).IsRoot u
  · rw [at_root hz hu]
    have hw := h _ hu
    have ht := zoom_order (i := i) (R := center u P)
      (by rw [coeffX_center]; exact mt comp_X_add_C_eq_zero_iff.mp hn)
      (n := r) ⟨_,zoom_eq hw⟩
    rw [coeffX_center,order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at ht
    omega
  rw [rootMultiplicity_eq_zero hu,mul_zero]
  omega

theorem Frame.coefficients (h : Frame A B z J) (i : ℕ) :
    cubic z^(3-i) ∣ coeffX A i ∧ cubic z^(5-i) ∣ coeffX B i :=
  ⟨divides (r := 3) (fun _ ht => (h.width ht).1) h.zn i,
    divides (r := 5) (fun _ ht => (h.width ht).2) h.zn i⟩

end J2.TripleSpectrum
