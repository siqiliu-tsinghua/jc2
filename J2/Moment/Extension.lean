module

public import J2.Moment.Bound

/-! # Extending truncated polynomial quotients by multiplication -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R S G : Plane K} {d m n i j N : ℕ}

theorem axis_left {a : ℤ} (h : Bound ordinary P a) : Bound (axis 0) P a := by
  intro t ht
  have := h _ ht
  rw [wt_ordinary,degree_pair] at this
  rw [wt_axis]; omega

theorem axis_right {a : ℤ} (h : Bound ordinary P a) : Bound (axis 1) P a := by
  intro t ht
  have := h _ ht
  rw [wt_ordinary,degree_pair] at this
  rw [wt_axis]; omega

theorem terminal_term (h : Bound ordinary P i) (he : x K^i ∣ P) :
    ∃ c : K, P = C c*x K^i := by
  refine ⟨entry P i 0,?_⟩
  ext t
  rw [show C (entry P i 0)*x K^i = monomial (idx i 0) (entry P i 0) by
    rw [monomial_pair,idx_left,idx_right,pow_zero,mul_one],coeff_monomial]
  split
  · rename_i he; rw [← he]; rfl
  rename_i hn
  by_contra hu
  have := h t (mem_support_iff.mpr hu)
  rw [wt_ordinary,degree_pair] at this
  have ht : t 0 < i := by
    by_contra hp
    exact hn (exp_ext (by simp; omega) (by simp; omega))
  exact hu (by simpa [entry] using x_dvd_entry he ht (t 1))

/-- A polynomial of total degree at most d giving Q/P modulo X^N. -/
structure Approx (P Q R : Plane K) (d N : ℕ) : Prop where
  degree : Bound ordinary R d
  error : x K^N ∣ Q-P*R

theorem Quiet.approx (h : Quiet P Q m N) (hp : MonicY P m) (hm : 0 < m)
    (hb : Bound ordinary P m) (hq : Bound ordinary Q n) (hd : m+d = n) :
    ∃ R, Approx P Q R d N := by
  obtain ⟨Z,_,hz,hZ⟩ := h.clear hp hm (axis_right hq)
  refine ⟨Z,?_,hZ⟩
  have hh := bound hb hq (k := m) (by simp [degree_pair]) (hp.border_top.trans_ne one_ne_zero)
    hz hZ
  exact hh.mono (by omega)

namespace Approx

theorem multiply (h : Approx P Q R d i) (hg : Bound ordinary G j) :
    Approx P (G*Q) (G*R) (j+d) i := by
  refine ⟨by rw [Nat.cast_add]; exact hg.mul h.degree,?_⟩
  rw [mul_left_comm P G,← mul_sub]
  exact dvd_mul_of_dvd_right h.error G

theorem compare (h : Approx P Q R d i) (g : Approx P Q S d j)
    (hp : border P ≠ 0) (hi : i ≤ j) : x K^i ∣ S-R := by
  apply x_pow_cancel hp
  convert dvd_sub h.error ((pow_dvd_pow _ hi).trans g.error) using 1
  ring

theorem extend (h : Approx P Q R d i) (g : Approx P Q S d j)
    (hp : border P ≠ 0) (hd : d < i) (hi : i ≤ j) : Approx P Q R d j := by
  have he := (axis_left g.degree).equal_of_dvd (axis_left h.degree)
    (Nat.cast_lt.mpr hd) (h.compare g hp hi)
  rwa [← he]

theorem add_term (h : Approx P Q R d d) (g : Approx P Q S d j)
    (hp : border P ≠ 0) (hj : d ≤ j) :
    ∃ c : K, Approx P Q (R+C c*x K^d) d j := by
  obtain ⟨c,hc⟩ := terminal_term (g.degree.sub h.degree) (h.compare g hp hj)
  rw [sub_eq_iff_eq_add',eq_comm] at hc
  exact ⟨c,hc ▸ g⟩

theorem recover (h : Approx P Q R d i) (g : Approx P (G*Q) (G*R) n j)
    (hg : border G ≠ 0) : Approx P Q R d j := by
  have ht := g.error
  rw [mul_left_comm P G,← mul_sub] at ht
  exact ⟨h.degree,x_pow_cancel hg ht⟩

theorem improve (h : Approx P Q R d i) (hg : Bound ordinary G n) (hn : border G ≠ 0)
    (hp : MonicY P m) (hm : 0 < m) (hb : Bound ordinary P m)
    (hq : Bound ordinary Q (↑(m+d:ℕ))) (ht : Quiet P (G*Q) m j)
    (hd : n+d < i) (hi : i ≤ j) : Approx P Q R d j := by
  obtain ⟨S,hs⟩ := ht.approx hp hm hb (n := n+(m+d)) (d := n+d)
    (by rw [Nat.cast_add]; exact hg.mul hq) (by omega)
  exact h.recover ((h.multiply hg).extend hs hp.border_ne hd hi) hn

theorem correct (h : Approx P Q R d i) (hg : Bound ordinary G n)
    (hp : MonicY P m) (hm : 0 < m) (hb : Bound ordinary P m)
    (hq : Bound ordinary Q (↑(m+d:ℕ))) (ht : Quiet P (G*Q) m j)
    (hd : n+d = i) (hi : i ≤ j) :
    ∃ c : K, Approx P (G*Q) (G*R+C c*x K^i) i j := by
  subst i
  obtain ⟨S,hs⟩ := ht.approx hp hm hb (n := n+(m+d)) (d := n+d)
    (by rw [Nat.cast_add]; exact hg.mul hq) (by omega)
  exact (h.multiply hg).add_term hs hp.border_ne hi

end Approx

end J2.Moment
