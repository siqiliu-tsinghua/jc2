module

public import J2.GD.Reflection
public import J2.GD.Jet.Support
public import J2.Poles.Angle

/-! # First gap of the terminal quotient -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {A B R T f g : Polynomial K} {u v L : K} {m n b r s k q : ℕ}

namespace GD

theorem first_product (hb : 0 < b) (ht : T.natDegree < b) (f : Polynomial K) :
    (expand K b f*T).coeff b = f.coeff 1*T.coeff 0 := by
  rw [coeff_product,Finset.sum_eq_single b]
  · rw [Nat.sub_self,coeff_expand hb,ite_eq_left (dvd_refl _),Nat.div_self hb]
  · intro i hi h
    have hl := Finset.mem_range.mp hi
    by_cases hz : i = 0
    · rw [hz,Nat.sub_zero,coeff_eq_zero_of_natDegree_lt ht,mul_zero]
    have hn : ¬ b ∣ i := fun hd => (Nat.le_of_dvd (by omega) hd).not_gt (by omega)
    rw [coeff_expand hb,ite_eq_right hn,zero_mul]
  · simp

/-- When the gap between the two degrees is b-1, a short remainder
identifies the linear terms of the two reversed and compressed rows. -/
theorem Reflected.same_first (hf : Reflected b m A u f) (hg : Reflected b n B v g)
    (hv : v ≠ 0) (ha : A.natDegree = m) (hb : B.natDegree = n)
    (hm : 0 < m) (ht : m+b = n+1) (hp : 0 < b)
    (hd : R.degree < m) (hr : R.coeff (m-1) = 0) (hdiv : A ∣ B-R) :
    g.coeff 1 = f.coeff 1 := by
  obtain ⟨T,hT⟩ := hdiv
  have hl := Poles.Square.quotient_bound ha hm (n := b-1) (hb.trans (by omega)) hd hT
  have hn : m+(b-1) = n := by omega
  have he := congrArg (reflect n) hT
  rw [reflect_sub,hg.eqn,← hn,reflect_mul _ _ ha.le hl,hf.eqn,mul_assoc] at he
  have h₀ := congrArg (fun p => coeff p 0) he
  have h₁ := congrArg (fun p => coeff p b) he
  have hs : (reflect (b-1) T).natDegree < b :=
    natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  rw [coeff_sub,coeff_C_mul,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,
    (degree_lt_iff_coeff_zero R m).mp hd _ (by omega),sub_zero,coeff_C_mul,mul_coeff_zero,
    coeff_expand hp,coeff_expand hp,ite_eq_left (dvd_zero _),Nat.zero_div,hf.base,hg.base,
    mul_one,ite_eq_left (dvd_zero _),one_mul] at h₀
  rw [coeff_sub,coeff_C_mul,coeff_reflect,revAt_le (by omega),
    show m+(b-1)-b = m-1 by omega,hr,sub_zero,coeff_C_mul,first_product hp hs,
    coeff_expand hp,ite_eq_left (dvd_refl _),Nat.div_self hp] at h₁
  apply mul_left_cancel₀ hv
  linear_combination h₁ - f.coeff 1*h₀

end GD

variable [CharZero K]

/-- The coefficient at the first possible residue index is forced by the
odd source when the first compressed polynomial has degree at most two. -/
theorem first_gap (ha : A.natDegree = r*k) (hdB : B.natDegree = s*k)
    (hA : ∀ i ≤ r*k, ¬ b ∣ r*k-i → A.coeff i = 0)
    (hB : ∀ i ≤ s*k, ¬ b ∣ s*k-i → B.coeff i = 0)
    (h : r*A*derivative B - s*derivative A*B = C L) (hL : L ≠ 0)
    (hr₁ : 1 < r) (hs : r < s) (hk : 0 < k) (hb : 0 < b)
    (hm : r*k < 3*b) (hn : r*k+b = s*k+1)
    (he : b*q+1 = r*k+s*k) (hq : ¬ 2 ∣ q) (ht : 1 < q)
    (hd : R.degree < ↑(r*k:ℕ)) (hdiv : A ∣ B-R) : R.coeff (r*k-1) ≠ 0 := by
  have hr := Nat.zero_lt_of_lt hr₁
  have hp := Nat.mul_pos hr hk
  have hu : A.coeff (r*k) ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; rw [hz,natDegree_zero] at ha; omega)
  have hv : B.coeff (s*k) ≠ 0 := by
    rw [← hdB,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; rw [hz,natDegree_zero] at hdB; omega)
  obtain ⟨f,hf⟩ := GD.reflected hb ha.le hu rfl hA
  obtain ⟨g,hg⟩ := GD.reflected hb hdB.le hv rfl hB
  have hx := hf.bracket hg hu hv hb ha.le hdB.le (by ring : s*(r*k) = r*(s*k)) he h
  have hl := div_ne_zero hL (mul_ne_zero (mul_ne_zero hu hv) (Nat.cast_ne_zero.mpr hb.ne'))
  have h₁ : g.natDegree < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [mul_comm q]
    exact hg.low.trans_lt (by have := hr₁.trans_le (Nat.le_mul_of_pos_right r hk); omega)
  have h₂ : f.natDegree ≤ 2 := Nat.le_of_lt_succ
    (Nat.lt_of_mul_lt_mul_right (hf.low.trans_lt hm))
  have hy := GD.quadratic_source hl hr hf.base hg.base h₁ hx h₂ hq
  intro hz
  have hc := hf.same_first hg hv ha hdB hp hn hb hd hz hdiv
  have hw := GD.theta_recurrence s r g (show f.eval 0 = 1 by rw [← coeff_zero_eq_eval_zero,hf.base]) 1
  rw [hx,coeff_C_mul_X_pow,ite_eq_right (by omega),Finset.sum_range_one,hc] at hw
  norm_num [hg.base] at hw
  apply (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hs.ne' : (s:K) ≠ r) : (s:K)-r ≠ 0) hy)
  linear_combination -hw

theorem Chart.first_gap [IsAlgClosed K] {P Q : Plane K} {D c a d N i : ℕ}
    (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (hd : b*D = a*k+d) (hd' : 0 < d)
    (he : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (hm : r*k < 3*b) (hn : r*k+b = s*k+1)
    (h₀ : b*q+1 = r*k+s*k) (hq : ¬ 2 ∣ q) (ht : 1 < q)
    (hi : b*i+a*(r*k-1) = a*(s*k)) (hN : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hw : Residue.Value P Q (r*k) N i 0) : False := by
  obtain ⟨J,hJ,hj⟩ := h.equation
  have h₁ := h.first.column_degree t.ap t.bp t.first
  have h₂ := h.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,hc,hdiv⟩ := hw.leading (Nat.mul_pos h.rp h.kp) t.ap t.bp
    t.first t.second hi hN h₁
  have hl : (b:K)*J/d ≠ 0 := div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') hJ)
    (Nat.cast_ne_zero.mpr hd'.ne')
  exact J2.first_gap h₁ h₂ (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (t.end_eqn hj hd hd' he) hl h.left h.right h.kp
    t.bp hm hn h₀ hq ht hr hdiv (hc.trans (zero_mul _))

end J2
