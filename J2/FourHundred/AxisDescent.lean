module

public import J2.FourHundred.AxisRoot

/-! # Propagation of a cubic right factor by descent on the remainder -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

theorem Law.diff_degree [CharZero K] (s : Law K) (hp : p.natDegree = 9)
    (hq : q.natDegree = 15) (hw : w.natDegree < 15) :
    (s.diff 1 p q (q-w)).natDegree = 30 := by
  let r := w^2-C (3:K)*q*w-C s.a*p^3-C s.b*p*(q+(q-w))-
    C s.d*p^2-C s.e*(q+(q-w))-C s.g*p
  have hl : r.natDegree < 30 := by
    unfold r
    compute_degree
    all_goals omega
  have hd : (C (3:K)*q^2).natDegree = 30 := by
    rw [natDegree_C_mul (by norm_num),natDegree_pow,hq]
  have he : s.diff 1 p q (q-w) = C (3:K)*q^2+r := by
    simp only [diff,r,map_ofNat]
    ring
  rw [he,natDegree_add_eq_left_of_natDegree_lt (by omega),hd]

theorem Law.form_comp (s : Law K) (f g t : K[X]) :
    (s.form 1 f g).comp t = s.form 1 (f.comp t) (g.comp t) := by
  simp only [form,sub_comp,mul_comp,pow_comp,C_comp,one_comp]

theorem Law.step [CharZero K] (s : Law K) (hp : p.natDegree = 9)
    (hq : q.natDegree = 15) (low : (s.form 1 p q).natDegree ≤ 21)
    (ht : t.natDegree = 3) (hf : p = f.comp t)
    (hg : q-g.comp t ≠ 0) (hw : (q-g.comp t).natDegree < 15) :
    3 ∣ (q-g.comp t).natDegree := by
  have hd := s.diff_degree hp hq hw
  rw [sub_sub_cancel] at hd
  have he := s.diff_mul 1 p q (g.comp t)
  have hd' : (s.diff 1 p q (g.comp t)*(q-g.comp t)).natDegree =
      30+(q-g.comp t).natDegree := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < (s.diff 1 p q (g.comp t)).natDegree)) hg,hd]
  have hh : (s.form 1 f g).natDegree*3 = 30+(q-g.comp t).natDegree := by
    rw [← ht,← natDegree_comp,form_comp,← hf,← sub_sub_cancel (s.form 1 p q) (s.form 1 p (g.comp t)),he,
      natDegree_sub_eq_right_of_natDegree_lt (by omega),hd']
  omega

theorem reduce_degree (ht : t.natDegree = 3) (hm : t.Monic)
    (hw : w ≠ 0) (hk : w.natDegree = 3*k) :
    (w-C w.leadingCoeff*t^k).degree < w.degree := by
  have hl := leadingCoeff_ne_zero.mpr hw
  apply degree_sub_lt_left _ hw
  · rw [leadingCoeff_mul,leadingCoeff_C,(hm.pow k).leadingCoeff,mul_one]
  · rw [degree_eq_natDegree hw,degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hl)
      (pow_ne_zero k hm.ne_zero)),natDegree_C_mul hl,natDegree_pow,ht,hk]
    simp [Nat.mul_comm]

theorem Normal.share [CharZero K] (h : Normal p q) (ht : t.natDegree = 3)
    (hm : t.Monic) (hf : p = f.comp t) : ∃ g : K[X], q = g.comp t := by
  obtain ⟨a,b,c,d,e,f',g',hl⟩ := h.relation
  let s : Law K := ⟨a,b,c,d,e,f',g'⟩
  have low : (s.form 1 p q).natDegree ≤ 21 := by simpa [Law.form,s] using hl
  suffices ∀ (n : ℕ), n ≤ 15 → ∀ g : K[X], (q-g.comp t).degree < ↑n → ∃ g : K[X], q = g.comp t by
    apply this 15 le_rfl (X^5)
    rw [pow_comp,X_comp,← h.dq,← degree_eq_natDegree h.monicQ.ne_zero]
    apply degree_sub_lt_left _ h.monicQ.ne_zero (h.monicQ.leadingCoeff.trans
      (hm.pow 5).leadingCoeff.symm)
    rw [degree_eq_natDegree h.monicQ.ne_zero,degree_eq_natDegree (hm.pow 5).ne_zero,
      natDegree_pow,h.dq,ht]
  intro n
  induction n with
  | zero =>
    intro _ g hg
    by_cases hw : q-g.comp t = 0
    · exact ⟨g,sub_eq_zero.mp hw⟩
    exact absurd ((natDegree_lt_iff_degree_lt hw).mpr hg) (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn g hg
    by_cases hw : q-g.comp t = 0
    · exact ⟨g,sub_eq_zero.mp hw⟩
    have hd := (natDegree_lt_iff_degree_lt hw).mpr hg
    obtain ⟨k,hk⟩ := s.step h.dp h.dq low ht hf hw (by omega)
    apply ih (by omega) (g+C (q-g.comp t).leadingCoeff*X^k)
    rw [add_comp,mul_comp,C_comp,pow_comp,X_comp,← sub_sub]
    refine (reduce_degree ht hm hw hk).trans_le ?_
    rw [degree_eq_natDegree hw]
    exact_mod_cast Nat.le_of_lt_succ hd

theorem Normal.indecomposable [CharZero K] (h : Normal p q) (ht : t.natDegree = 3)
    (hm : t.Monic) (hf : p = f.comp t) : False := by
  obtain ⟨g,hg⟩ := h.share ht hm hf
  have hr := h.regular
  rw [hf,hg,derivative_comp,derivative_comp] at hr
  have hd := natDegree_eq_zero_of_isUnit (hr.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _))
  rw [natDegree_derivative,ht] at hd
  contradiction

end J2.FourHundred.Axis
