module

public import J2.Local.Reflect
public import J2.Local.Terminal

/-! # A direct critical branch with vertical second coordinate

This retains both border polynomials through the critical translation
and through descent from the other end of the Newton polygon.
-/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {g r s M B u v D c k a b : ℕ}

theorem Branch.col_ne (h : Branch P Q H z g r s M B u v D c k) : col H ≠ 0 :=
  profile_ne h.homogeneous (by decide : (1:Fin 2) ≠ 0) (by rw [mixed_zero]; have := h.edge.pos; omega) h.base_ne

/-- A lower and an upper bound for the unshifted zero root. -/
theorem Branch.col_zero (h : Branch P Q H z g r s M B u v D c k) :
    D ≤ u*(col H).rootMultiplicity 0 ∧ c*(col H).rootMultiplicity 0 ≤ D := by
  rw [row_order_zero]
  have ht : Top (-axis 1) H (-((col H).natTrailingDegree:ℤ)) :=
    profile_bottom h.homogeneous (by decide : (1:Fin 2) ≠ 0) (by rw [mixed_zero]; have := h.edge.pos; omega) h.base_ne
  constructor
  · obtain ⟨m,hm,he⟩ := ht.realized
    rw [wt_neg,wt_axis] at he
    have hw := wt_eq_of_mem h.homogeneous hm
    rw [wt_mixed,← Nat.cast_mul] at hw
    have := mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (m 0))
    rw [← show m 1 = (col H).natTrailingDegree by omega]
    omega
  · obtain ⟨p,_,hp,_,he,_⟩ := h.powers
    obtain ⟨m,hm,hx⟩ := h.crossing.start
    rw [← h.leading_left.unique h.crossing.top,he] at hm
    have hle := ((ht.pow r).C_mul hp).bound _ hm
    rw [wt_neg,wt_axis,mul_neg,neg_le_neg_iff] at hle
    rw [← he] at hm
    have hw := (mem_face_iff.mp hm).2
    rw [wt_mixed,Nat.cast_mul] at hw
    have hc : (c:ℤ) = (u:ℤ)-v := by have := h.edge.sum; have := h.edge.slope; omega
    have hr : 0 < (r:ℤ) := by exact_mod_cast h.degrees.left_pos
    have := h.edge.slope
    have ht' : (c:ℤ)*(col H).natTrailingDegree ≤ D := by
      apply le_of_mul_le_mul_left _ hr
      rw [hc]
      have h₁ := mul_le_mul_of_nonneg_left hle (show (0:ℤ) ≤ u-v by omega)
      have h₂ : (m 0:ℤ) ≤ m 1 := by omega
      linear_combination h₁ + (v:ℤ)*h₂ + hw
    exact_mod_cast ht'

open Polynomial in
theorem not_full_of_order {f : Polynomial K} (hf : f ≠ 0) (hp : 0 < f.rootMultiplicity z)
    (hl : f.rootMultiplicity z < f.natDegree) :
    ∀ w : K, f.rootMultiplicity w ≠ f.natDegree := by
  intro w hw
  by_cases he : z = w
  · rw [he,hw] at hl
    exact (lt_irrefl _ hl)
  obtain ⟨p,hp',hr⟩ := full_multiplicity hf rfl hw
  have h₀ := (rootMultiplicity_pos hf).mp hp
  rw [IsRoot,hr,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C] at h₀
  exact mul_ne_zero hp' (pow_ne_zero _ (sub_ne_zero.mpr he)) h₀

open Polynomial in
def movedCol (H : Plane K) (z : K) : Polynomial K := (col H).comp (X+C z)

variable [CharZero K]

open Polynomial in
theorem Branch.moved (h : Branch P Q H z g r s M B u 1 D c k) :
    let f := movedCol H (z^u)
    f ≠ 0 ∧ f.natDegree = B ∧ f.rootMultiplicity 0 = k ∧
      f.rootMultiplicity (-(z^u)) = (col H).rootMultiplicity 0 := by
  have hd : (movedCol H (z^u)).natDegree = B := by
    rw [movedCol,natDegree_comp,natDegree_X_add_C,h.col_degree,mul_one]
  refine ⟨fun hz => ?_,hd,?_,?_⟩
  · rw [hz,natDegree_zero] at hd
    have := h.edge.height
    omega
  · rw [movedCol,order_comp h.col_ne (by rw [map_add,derivative_C]; simp),
      eval_add,eval_C,eval_X,zero_add,h.col_order]
  · rw [movedCol,order_comp h.col_ne (by rw [map_add,derivative_C]; simp),
      eval_add,eval_C,eval_X,neg_add_cancel]

open MvPolynomial in
theorem Branch.col_chart (h : Branch P Q H z g r s M B u 1 D c k) :
    Chart (centerFace (mixed u 1) (↑(r*D : ℕ)) 1 (z^u) P)
      (centerFace (mixed u 1) (↑(s*D : ℕ)) 1 (z^u) Q) r s D c k := by
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hP := h.leading_left.bound
  have hQ := h.leading_right.bound
  rw [Nat.cast_one] at hP hQ hf hg
  have ht := h.chart
  refine ⟨ht.left,ht.right,ht.coprime,ht.dp,ht.heavy,ht.bound,
    starts_reindex hP hp hf h.col_ne h.col_order,starts_reindex hQ hq hg h.col_ne h.col_order,
    _,mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by decide : (1:ℤ) ≠ 0))) hJ,?_⟩
  have he := centerFace_source (column_source hP hQ hj) (z^u)
  have hc : (c:ℤ) = (u:ℤ)-1 := by have := h.edge.up; have := h.edge.sum; omega
  rw [← hc,← Nat.cast_add,← add_mul,← Nat.cast_sub ht.bound,Int.toNat_natCast] at he
  exact he

open Polynomial in
omit [CharZero K] in
theorem scaled_pow_mixed {f : Polynomial K} {p : K} (hf : f ≠ 0) (hp : p ≠ 0)
    (hr : 0 < r) (hk : 0 < f.rootMultiplicity z) (hl : f.rootMultiplicity z < f.natDegree) :
    ∀ w : K, (C p*f^r).rootMultiplicity w ≠ (C p*f^r).natDegree := by
  have hn := mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero r hf)
  apply not_full_of_order (z := z) hn
  · rw [rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,order_pow hf]
    exact Nat.mul_pos hr hk
  · rw [rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,order_pow hf,
      natDegree_C_mul hp,natDegree_pow]
    exact Nat.mul_lt_mul_of_pos_left hl hr

variable [IsAlgClosed K]

theorem Branch.direct (h : Branch P Q H z g r s M D u 1 D c k)
    (hlim : g = D*u) (hk : k < D) (hc : 1 < c) (hab : Nat.Coprime a b)
    (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hn : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hd : ∀ t : ℤ, (↑(r*D : ℕ):ℤ) ∣ (↑(s*D : ℕ):ℤ)*t →
      (↑(r*D : ℕ):ℤ) ∣ (c:ℤ)*t → (↑(r*D : ℕ):ℤ) ∣ t) :
    ∃ U V : Plane K, ∃ p q J : K, p ≠ 0 ∧ q ≠ 0 ∧
      AxisData (r*D) (s*D) c ((r+s)*D-c) U V
        (Polynomial.C p*movedCol H (z^u)^r) (Polynomial.C q*movedCol H (z^u)^s) J ∧
      Tie U V r s k a b ∧ Level (dir 1 (↑(u+1 : ℕ))) U (r*D) := by
  obtain ⟨U,V,a',b',d,e,path,h',t,w,hw,_⟩ := h.col_chart.terminal hn
  have ht := w.critical_eq hw h'.bound (Nat.mul_pos (Nat.add_pos_left h'.rp _) h'.kp)
  have hh : b'*a = a'*b := by
    have h₁ : 0 < (r+s)*k-1 := by
      have h₂ := Nat.le_mul_of_pos_right (r+s) h'.kp
      have := h'.left
      omega
    apply Nat.eq_of_mul_eq_mul_right h₁
    rw [mul_assoc,← he,mul_left_comm,ht]
    ac_rfl
  obtain ⟨rfl,rfl⟩ := reduced_unique w.ap w.coprime hab hh
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  have hP := h.leading_left.bound
  have hQ := h.leading_right.bound
  rw [Nat.cast_one] at hP hQ hf hg
  obtain ⟨J,hJ,hj⟩ := h'.equation
  obtain ⟨hnf,hdf,hkf,_⟩ := h.moved
  refine ⟨U,V,p,q,J,hp,hq,⟨?_,?_,?_,?_,Nat.mul_pos h'.rp h'.dp,?_,?_,
    by exact_mod_cast hc,?_,hd,hJ,hj⟩,t,?_⟩
  · exact path.border_eq.1.trans (centerFace_border hP hf _)
  · exact path.border_eq.2.trans (centerFace_border hQ hg _)
  · exact mul_ne_zero (Polynomial.C_ne_zero.mpr hp) (pow_ne_zero _ hnf)
  · exact mul_ne_zero (Polynomial.C_ne_zero.mpr hq) (pow_ne_zero _ hnf)
  · rw [Polynomial.natDegree_C_mul hp,Polynomial.natDegree_pow,hdf]
  · exact scaled_pow_mixed (z := 0) hnf hp h'.rp (hkf.symm ▸ h'.kp) (by rw [hkf,hdf]; exact hk)
  · rw [Nat.cast_sub h'.bound,add_mul,Nat.cast_add]
  · have hu := centerFace_column hP (by omega : (0:ℤ) ≤ u+1) (z^u)
    have hv := centerFace_column hQ (by omega : (0:ℤ) ≤ u+1) (z^u)
    have hu' := (path.bounds (by
      intro n _ hn'
      rw [dir_zero,dir_one]
      have := h.edge.sum
      omega) hu hv).1
    rw [h.degrees.left,hlim] at hu'
    unfold Level
    rw [dir_one,Nat.cast_add,Nat.cast_one]
    convert hu' using 1
    push_cast; ring

end J2
