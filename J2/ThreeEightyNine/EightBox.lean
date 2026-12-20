module

public import J2.Eightfold.Fourteen
import J2.Eightfold.Full
public import J2.ThreeEightyNine.EightTerminal

/-! # Parity and the fourteenth row rule out the sextic rectangle -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Eightfold NinetyNine.Eight Double.Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H V S T L : Plane K} {F : Family K} {J d z : K} {f A G W t u a b : K[X]}

private theorem odd_degree {D M : K[X]} (hs : Square f D M) (hf : f = X^8*F.poly)
    (h : F.poly.natDegree = 25) (hu : u ≠ 0) (hw : W ≠ 0)
    (he : F.poly^7 = u*W)
    (ho : ∀ z : K, (F.poly.rootMultiplicity z ≤ 1 ∧ W.rootMultiplicity z = 0) ∨
      (F.poly.rootMultiplicity z = 8 ∧ W.rootMultiplicity z = 4)) :
    167 ≤ u.natDegree ∧ u.natDegree % 2 = 1 := by
  have hc := hs.degree
  rw [hf,natDegree_mul (pow_ne_zero _ X_ne_zero) F.ne,natDegree_X_pow,h] at hc
  have hl := hs.lower (by omega)
  have hd : X^4*W ∣ D^4 := by
    apply dvd_orders (mul_ne_zero (pow_ne_zero _ X_ne_zero) hw)
    intro z
    have hm := hs.order z
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) F.ne),
      order_pow X_ne_zero] at hm
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hw),
      order_pow X_ne_zero,order_pow hs.heavy]
    have := hs.orders z
    rcases ho z with h|h <;> omega
  have ht := natDegree_le_of_dvd hd (pow_ne_zero _ hs.heavy)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hw,natDegree_X_pow,natDegree_pow] at ht
  obtain ⟨c,M,hc',hm⟩ := pow_of_orders (n := 4) hw (fun z => by
    rcases ho z with h|h
    · rw [h.2]; decide
    · rw [h.2])
  have ha := congrArg natDegree he
  rw [natDegree_pow,h,natDegree_mul hu hw,hm,natDegree_C_mul hc',natDegree_pow] at ha
  rw [hm,natDegree_C_mul hc',natDegree_pow] at ht
  omega

omit [IsAlgClosed K] in
private theorem fourth (h : F.poly.natDegree = 25) (hu : u ≠ 0) (ho : u.natDegree % 2 = 1)
    (he : u^3-3*b = C d*s F^4) (hb : 4*b = (u*a)^2) :
    u.natDegree ≤ 167 ∧ u.natDegree+a.natDegree = 252 := by
  have hs : (s F).natDegree = 126 := by
    rw [s,natDegree_mul X_ne_zero (pow_ne_zero _ F.ne),natDegree_X,natDegree_pow,h]
  have ht : 3*b = u^3-C d*s F^4 := by linear_combination -he
  have h₁ : (3*b).natDegree = 3*u.natDegree ∨
      ((3*b).natDegree = 504 ∧ 3*u.natDegree < 504) := by
    rw [ht]
    by_cases hd : d = 0
    · exact .inl (by simp [hd,natDegree_pow])
    have hr : (C d*s F^4).natDegree = 504 := by
      rw [natDegree_C_mul hd,natDegree_pow,hs]
    by_cases hl : 504 < 3*u.natDegree
    · exact .inl (by rw [natDegree_sub_eq_left_of_natDegree_lt
        (by rw [natDegree_pow,hr]; omega),natDegree_pow])
    exact .inr ⟨by rw [natDegree_sub_eq_right_of_natDegree_lt
      (by rw [natDegree_pow,hr]; omega),hr],by omega⟩
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,mul_zero,natDegree_zero] at h₁
    omega
  have ha : a ≠ 0 := by
    intro hz
    simp [hz,hn] at hb
  rw [natDegree_mul (by norm_num) hn,natDegree_ofNat,zero_add] at h₁
  have h₂ := congrArg natDegree hb
  rw [natDegree_mul (by norm_num) hn,natDegree_ofNat,natDegree_pow,natDegree_mul hu ha] at h₂
  omega

omit [IsAlgClosed K] in
private theorem incompatible (h : F.poly.natDegree = 25) (hu : u ≠ 0)
    (hl : 167 ≤ u.natDegree) (ho : u.natDegree % 2 = 1)
    (he : u^3-3*b = C d*s F^4) (hb : 4*b = (u*(A+3*t^2))^2)
    (hg : G.natDegree ≤ 53)
    (hx : ode F 14 (u^3*(A-3*t^2)) = -2*C J*F.poly^22*G) : False := by
  obtain ⟨hh,ha⟩ := fourth h hu ho he hb
  have ht : (6*t^2).natDegree = 2*t.natDegree := by
    by_cases hn : t = 0
    · simp [hn]
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_ofNat,zero_add,natDegree_pow]
  have hy : (A-3*t^2).natDegree ≥ (A+3*t^2).natDegree ∧
      3*u.natDegree+(A-3*t^2).natDegree ≠ 588 := by
    rw [show A-3*t^2 = A+3*t^2-6*t^2 by ring]
    rcases lt_or_gt_of_ne (show (A+3*t^2).natDegree ≠ (6*t^2).natDegree by omega) with hi|hi
    · rw [natDegree_sub_eq_right_of_natDegree_lt hi]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hi]
    omega
  have hn : A-3*t^2 ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hy; omega
  have hd : (u^3*(A-3*t^2)).natDegree = 3*u.natDegree+(A-3*t^2).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hu) hn,natDegree_pow]
  have hr := resonant_degree (m := 14) (F := F) (mul_ne_zero (pow_ne_zero 3 hu) hn) (by
    rw [hx,hd,h]
    apply lt_of_le_of_lt natDegree_mul_le
    have hv : (-2*C J*F.poly^22).natDegree ≤ 550 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow,h]
      have := natDegree_mul_le (p := (-2:K[X])) (q := C J)
      rw [natDegree_neg,natDegree_ofNat,natDegree_C] at this
      omega
    omega)
  rw [hd,h] at hr
  omega

theorem no_box_of_slice (h : Many 33 P Q f J) (hp : Bound (axis 0) P 6)
    (hq : Bound (axis 0) Q 9) (hh : (slice (revX 6 P) 5).natDegree ≤ 66) : False := by
  obtain ⟨F,hF,hstep⟩ := h.family
  have ht := tie (h.at_zero h.origin (by decide))
  have h₁ := arbitrary_block (F := F) (e := 2) hp (by simpa using ht.first)
    (h.first.trans (by rw [hF])) (by omega)
  have h₂ := arbitrary_block (F := F) (e := 3) hq (by simpa using ht.second)
    (h.second.trans (by rw [hF])) (by omega)
  have hj := revX_jac (J := J) h.equation hp hq
  obtain ⟨_,_,hu,hv⟩ := scaled_pair h₁ h₂ hj
  obtain ⟨S,T,L,G,hb,c,h₀⟩ := small_lift hu hv hj
  have hpos := h.positions hF hu hp hb.toBase h₀
  obtain ⟨h₂,h₁,he⟩ := hb.compare
  have hn : slice T 2 ≠ 0 := by
    intro hz
    simp [hz,ode,h.jn,F.ne] at he
  obtain ⟨d,hs⟩ := hb.fourth_power h₂ h₁
  obtain ⟨t,hv,ht,hw,hr⟩ := factor hn h₂ h₁
  rw [hv,← mul_assoc (slice T 2^2),← pow_succ] at he
  have hd := h.degree
  rw [hF,natDegree_mul (by simp) F.ne,natDegree_X_pow] at hd
  have hf : F.poly.natDegree = 25 := by omega
  obtain ⟨W,hw',he',ho⟩ :=
    hpos.factor h.jn he (Light.recovered hb.toBase hu h₀ hv hw) ht hr hs
  obtain ⟨D,M,hm⟩ := h.square hp hq
  obtain ⟨hl,ho'⟩ := odd_degree hm hF hf hn hw' he' ho
  exact incompatible hf hn hl ho' hs hr (shift_degree_of_slice hb.toBase hh hf hu h₀)
    (fourteen hb hv hw)

theorem no_box (h : Many 33 P Q f J) (hp : Bound (axis 0) P 6)
    (hq : Bound (axis 0) Q 9) (hh : Bound (dir 1 4) P 264) : False := by
  apply no_box_of_slice h hp hq
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [slice_coeff,revX_entry (n := 6) hp (by decide)]
  by_contra he
  have hw := hh _ (MvPolynomial.mem_support_iff.mpr he)
  norm_num [wt_idx] at hw
  omega

variable {R : Plane K}

theorem Board.unbounded (g : Board P Q R f J)
    (low : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hp : Bound (axis 0) P 6) : False := by
  obtain ⟨z,hz⟩ := g.heavy
  obtain ⟨guide,o⟩ := g.orders
  have hq : Bound (axis 0) Q 9 :=
    guide.right (by decide) (by decide) o.vertex (by decide) hp g.table.monic.bound
  have hm : Many 33 (center z P) (center z Q) (f.comp (X+C z)) J := by
    refine ⟨g.toFace.translate z,?_,?_⟩
    · rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
    intro t
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    exact low _
  refine no_box hm (center_bound hp z) (center_bound hq z) ?_
  have hb : Bound (dir 1 4) P 264 := g.table.first
  simpa only [center,shiftY,pow_zero,mul_one] using hb.subst (bound_x K (dir 1 4))
    (bound_shiftY (w := dir 1 4) (n := 0) (by simp) z)

theorem Board.outside (h : Board P Q R f J)
    (low : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8) :
    ∃ U V D T p n, Board U V D f J ∧ Rows U V T ∧ Split U p n ∧
      ¬ Lead T 1 ∧ ¬ Lead T 2 ∧ (Lead T 3 → n ≠ 1) := by
  obtain ⟨U,V,D,g,hs⟩ := h.normalize
  have hn := g.unbounded low
  rcases hs with h₁₀|⟨p,n,s⟩
  · exact (hn (g.orders.2.cap (k := 10) (by decide) rfl h₁₀)).elim
  have ht : Residue.Table U V D 66 99 4 := g.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have he (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 3) (hd : Lead T q) : n ≠ 1 := by
    rintro rfl
    exact hn (s.terminal g hT hd hq (by omega) (.inl hq'))
  refine ⟨U,V,D,T,p,n,g,hT,s,?_,?_,he 3 (by decide) (by decide)⟩
  · exact fun hd => he 1 le_rfl (by decide) hd (s.single g hT hd le_rfl (by decide))
  exact fun hd => he 2 (by decide) (by decide) hd (s.single g hT hd (by decide) le_rfl)

end J2.ThreeEightyNine.Eights
