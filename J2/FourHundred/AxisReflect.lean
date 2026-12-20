module

public import J2.FourHundred.AxisMonic
public import J2.GD.Jet.Agree
import J2.FiveEight.Parity

/-! # The reversed equation and its three missing coefficients -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

structure Law (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K

def Law.form (s : Law K) (t p q : K[X]) :=
  q^3-p^5-
    C s.a*t*(p^3*q)-
    C s.b*t^2*(p*q^2)-
    C s.c*t^3*p^4-
    C s.d*t^4*(p^2*q)-
    C s.e*t^5*q^2-
    C s.f*t^6*p^3-
    C s.g*t^7*(p*q)

def Hole (k : ℕ) (p q : K[X]) : Prop :=
  ∃ r : K[X], r.natDegree < k ∧ Agree (k+1) q (p*r)

structure Reversed (s : Law K) (p q : K[X]) : Prop where
  first : p.eval 0 = 1
  second : q.eval 0 = 1
  dp : p.natDegree ≤ 9
  dq : q.natDegree ≤ 15
  absent : p.coeff 1 = 0
  eqn : X^24 ∣ s.form (X^3) p q
  down : Hole 4 q (p^2)
  up : Hole 7 p q
  square : Hole 13 (p^2) (q^2)

theorem reflect_degree (hf : f.natDegree ≤ m) : (reflect m f).natDegree ≤ m :=
  natDegree_reflect_le.trans (max_le le_rfl hf)

theorem reflect_order (h : f.natDegree+n ≤ m) : X^n ∣ reflect m f := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_reflect,revAt_le (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem Gap.hole (h : Gap m p q) (hm : 2 ≤ m) (hp : p.natDegree = m)
    (hq : q.natDegree ≤ m+n) :
    Hole (n+1) (reflect m p) (reflect (m+n) q) := by
  obtain ⟨t,u,he,hu⟩ := h.divide hm
  have hn : t.natDegree ≤ n := by
    by_cases hz : t = 0
    · simp [hz]
    have hd := natDegree_sub_le q u
    rw [sub_eq_iff_eq_add.mpr he] at hd
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)) hz,hp] at hd
    omega
  refine ⟨_,Nat.lt_succ_of_le (reflect_degree hn),?_⟩
  rw [he,reflect_add,Polynomial.reflect_mul _ _ hp.le hn]
  unfold Agree
  rw [add_sub_cancel_left]
  exact reflect_order (by omega)

private theorem term (hp : p.natDegree ≤ 9) (hq : q.natDegree ≤ 15)
    (he : 45 = m+(i*9+j*15)) (c : K) :
    reflect 45 (C c*(p^i*q^j)) =
      C c*X^m*((reflect 9 p)^i*(reflect 15 q)^j) := by
  have h₁ : (p^i).natDegree ≤ i*9 := by rw [natDegree_pow]; exact Nat.mul_le_mul_left i hp
  have h₂ : (q^j).natDegree ≤ j*15 := by rw [natDegree_pow]; exact Nat.mul_le_mul_left j hq
  rw [he,Polynomial.reflect_mul _ _ (by simp : (C c).natDegree ≤ m)
      ((natDegree_mul_le ..).trans (Nat.add_le_add h₁ h₂)),reflect_C,
    Polynomial.reflect_mul _ _ h₁ h₂,FiveEight.reflect_power hp,FiveEight.reflect_power hq]

theorem Normal.reverse (h : Normal p q) : ∃ s, Reversed s (reflect 9 p) (reflect 15 q) := by
  obtain ⟨a,b,c,d,e,f,g,hl⟩ := h.relation
  refine ⟨⟨a,b,c,d,e,f,g⟩,?_,?_,reflect_degree h.dp.le,reflect_degree h.dq.le,
    by rw [coeff_reflect,revAt_le (by decide)]; exact h.depressed,?_,?_,?_,?_⟩
  · rw [← h.dp]; exact reverse_origin h.monic
  · rw [← h.dq]; exact reverse_origin h.monicQ
  · have ht := reflect_order (m := 45) (n := 24) (by omega :
      (q^3-p^5-C a*(p^3*q)-C b*(p*q^2)-C c*(p^4*1)-C d*(p^2*q)-C e*(1*q^2)-
        C f*(p^3*1)-C g*(p*q)).natDegree+24 ≤ 45)
    have ha := term h.dp.le h.dq.le (i := 3) (j := 1) (m := 3) rfl a
    have hb := term h.dp.le h.dq.le (i := 1) (j := 2) (m := 6) rfl b
    have hc := term h.dp.le h.dq.le (i := 4) (j := 0) (m := 9) rfl c
    have hd := term h.dp.le h.dq.le (i := 2) (j := 1) (m := 12) rfl d
    have he := term h.dp.le h.dq.le (i := 0) (j := 2) (m := 15) rfl e
    have hf := term h.dp.le h.dq.le (i := 3) (j := 0) (m := 18) rfl f
    have hg := term h.dp.le h.dq.le (i := 1) (j := 1) (m := 21) rfl g
    simp only [pow_one,pow_zero] at ha hb hc hd he hf hg
    simp only [reflect_sub,ha,hb,hc,hd,he,hf,hg] at ht
    have h₁ : reflect 45 (q^3) = reflect 15 q^3 := FiveEight.reflect_power h.dq.le 3
    have h₂ : reflect 45 (p^5) = reflect 9 p^5 := FiveEight.reflect_power h.dp.le 5
    rw [h₁,h₂] at ht
    simpa only [Law.form,← pow_mul,one_mul,mul_one] using ht
  · have ht := h.down.hole (n := 3) (by decide) h.dq (by rw [natDegree_pow,h.dp])
    rw [show 15+3 = 2*9 from rfl,FiveEight.reflect_power h.dp.le] at ht
    exact ht
  · exact h.up.hole (n := 6) (by decide) h.dp h.dq.le
  · have ht := h.square.hole (n := 12) (by decide) (by rw [natDegree_pow,h.dp])
      (by rw [natDegree_pow,h.dq])
    rw [show 18+12 = 2*15 from rfl,show 18 = 2*9 from rfl,FiveEight.reflect_power h.dp.le,
      FiveEight.reflect_power h.dq.le] at ht
    exact ht

end J2.FourHundred.Axis
