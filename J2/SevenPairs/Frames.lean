module

public import J2.SevenPairs.Change
public import J2.Good.Blowup

/-! # The two rescaled frames and the degree ten branch at infinity -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

structure Frame (f g : K[X]) : Prop where
  top : f.coeff 7 = 1
  df : f.natDegree = 7
  lower : ∃ i < 7, f.coeff i ≠ 0
  cube : Projective f g
  gn : g ≠ 0

structure Near (f g : K[X]) : Prop extends Frame f g where
  center : f.coeff 6 = 0
  dg : g.natDegree ≤ 2
  source : ∃ c : K, cross f g = C c

structure Far (f g : K[X]) : Prop extends Frame f g where
  mono : ∃ b : K, b ≠ 0 ∧ g = C b*X^10
  source : ∃ c : K, cross f g = C c*X^16

theorem Model.mixed (h : Model f g) (t : K) :
    f.comp (X+C t) ≠ C ((f.comp (X+C t)).coeff 7)*X^7 := by
  intro he
  have hx : (X-C t)^7 ∣ f := by
    have hh := congrArg (fun p : K[X] => p.comp (X-C t)) he
    rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,C_comp,
      pow_comp,X_comp] at hh
    rw [hh]
    exact dvd_mul_left _ _
  have hr := (le_rootMultiplicity_iff (Good.ne_zero h.f0)).mpr hx
  obtain ⟨hf,hf'⟩ := (one_lt_rootMultiplicity_iff_isRoot (Good.ne_zero h.f0)).mp
    (by omega : 1 < f.rootMultiplicity t)
  have ht : t ≠ 0 := by
    intro hz
    rw [IsRoot,hz,← coeff_zero_eq_eval_zero,h.f0] at hf
    exact one_ne_zero hf
  obtain ⟨c,hc,hj⟩ := h.source
  rw [theta_eq] at hj
  have hh := congrArg (eval t) hj
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_pow,hf.eq_zero,hf'.eq_zero,
    mul_zero,zero_mul,sub_zero] at hh
  exact mul_ne_zero hc (pow_ne_zero _ ht) hh.symm

theorem taylor_six (h : f.natDegree ≤ 7) (t : K) :
    (f.comp (X+C t)).coeff 6 = 7*f.coeff 7*t+f.coeff 6 := by
  have hv : (hasseDeriv 6 f).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le ..).trans (by omega)
  rw [← taylor_apply,taylor_coeff,eq_X_add_C_of_natDegree_le_one hv,
    eval_add,eval_mul,eval_X,eval_C,eval_C,hasseDeriv_coeff,hasseDeriv_coeff]
  norm_num [Nat.choose]

theorem Model.center [CharZero K] [CharP (ResidueField A) 17] {z a : ResidueField A}
    (h : Model f g) (ha : a ≠ 0) (hf : RedPoly A f (C a*(X-C z)^7)) :
    ∃ t : K, Red A t z ∧ (f.comp (X+C t)).coeff 6 = 0 := by
  have hc (i : ℕ) := hf.coeff i
  have h₆ := hc 6
  have h₇ := hc 7
  rw [coeff_C_mul,sub_eq_add_neg,← map_neg,coeff_X_add_C_pow] at h₆ h₇
  norm_num [Nat.choose] at h₆ h₇
  have h₁ : (7:ResidueField A) ≠ 0 := by
    exact_mod_cast Good.natCast_nonzero (K := ResidueField A) (p := 17)
      (by decide : 0 < 7) (by decide)
  have h₂ := (Red.ofNat A 7).mul h₇
  have hn := mul_ne_zero h₁ ha
  refine ⟨-(f.coeff 6)/(7*f.coeff 7),?_,?_⟩
  · apply h₆.neg.solve h₂ hn (mul_div_cancel₀ _ (h₂.ne hn))
    ring
  rw [taylor_six h.df.le,mul_div_cancel₀ _ (h₂.ne hn),neg_add_cancel]

variable [IsAlgClosed K]

theorem Model.far (h : Model f g) (hf : RedPoly A f F) (hg : RedPoly A g G)
    (df : F.natDegree = 1) (dg : G.natDegree = 10) :
    ∃ p q : Polynomial (ResidueField A), Far p q := by
  obtain ⟨d,U,hs⟩ := scaled A h.df (by simpa using h.mixed 0)
  have hU : U ≠ 0 := ne_zero_of_natDegree_gt (hs.degree.trans_gt (by decide : 0 < 7))
  have hd := hs.far hf (by omega) (ne_zero_of_natDegree_gt (df.trans_gt (by decide : 0 < 1)))
  have hv := hg.far h.dg.le hd hs.nd
  have hn : G.coeff 10 ≠ 0 := by
    rw [← dg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (dg.trans_gt (by decide : 0 < 10)))
  have hx : RedPoly A (C d*(C d⁻¹*X)) X := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hs.nd,map_one,one_mul]
    exact RedPoly.var A
  obtain ⟨hp,he⟩ := reframe (p := C d⁻¹*X) h
    (by rw [natDegree_C_mul (inv_ne_zero hs.nd),natDegree_X])
    (d := d⁻¹) (by simp) (mul_ne_zero (inv_ne_zero hs.lead) (pow_ne_zero _ hs.nd))
    (pow_ne_zero 10 hs.nd) hs.red hv hU hx hs.nd X_ne_zero
  obtain ⟨i,hi,hi'⟩ := hs.lower
  exact ⟨_,_,⟨hs.top,hs.degree,⟨_,hi,hi'.trans_ne one_ne_zero⟩,hp,
    mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ X_ne_zero)⟩,⟨_,hn,rfl⟩,he⟩

theorem Model.near [CharZero K] [CharP (ResidueField A) 17] {a b z : ResidueField A}
    (h : Model f g) (hf : RedPoly A f (C a*(X-C z)^7))
    (hg : RedPoly A g (C b*(X-C z)^2)) (hz : z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ p q : Polynomial (ResidueField A), Near p q := by
  obtain ⟨t,ht,ht'⟩ := h.center ha hf
  let r := X+C t
  have hr := (RedPoly.var A).add ht.const
  have hf' : RedPoly A (f.comp r) (C a*X^7) := by
    simpa only [mul_comp,C_comp,pow_comp,sub_comp,X_comp,add_sub_cancel_right] using hf.comp hr
  have hg' : RedPoly A (g.comp r) (C b*X^2) := by
    simpa only [mul_comp,C_comp,pow_comp,sub_comp,X_comp,add_sub_cancel_right] using hg.comp hr
  obtain ⟨d,U,hs⟩ := scaled A (f := f.comp r) (n := 7)
    (by rw [natDegree_comp,h.df,show r = _ from rfl,natDegree_X_add_C]) (h.mixed t)
  have hd := hs.near hf' ha
  have hU : U ≠ 0 := ne_zero_of_natDegree_gt (hs.degree.trans_gt (by decide : 0 < 7))
  have hn : Good.dilate d⁻¹ (g.comp r) ≠ 0 := ne_zero_of_natDegree_gt (by
    rw [deg_scale (inv_ne_zero hs.nd),natDegree_comp,h.dg,show r = _ from rfl,
      natDegree_X_add_C]; exact (by decide : 0 < 10*1))
  obtain ⟨c,V,hc,hV,hV'⟩ := RedPoly.primitive A hn
  have hv := hg'.near (m := 2) (by rw [coeff_C_mul_X_pow,ite_eq_left rfl]; exact hb) hd hV
  let p := C d⁻¹*X+C t
  have hx : RedPoly A (C 1*p) (C z) := by
    rw [map_one,one_mul]
    simpa using (hd.const.mul (RedPoly.var A)).add ht.const
  have hu (f : K[X]) : f.comp p = Good.dilate d⁻¹ (f.comp r) := by
    change _ = (f.comp (X+C t)).comp (C d⁻¹*X)
    rw [comp_assoc,add_comp,X_comp,C_comp]
  obtain ⟨hp,i,he⟩ := reframe (p := p) h
    ((natDegree_add_le _ _).trans (by
      rw [natDegree_C_mul (inv_ne_zero hs.nd),natDegree_X,natDegree_C]
      decide)) (d := d⁻¹) (by simp [p])
    (mul_ne_zero (inv_ne_zero hs.lead) (pow_ne_zero _ hs.nd)) hc
    (by rw [hu]; exact hs.red) (by rw [hu]; exact hV) hU hx one_ne_zero (C_ne_zero.mpr hz)
  obtain ⟨j,hj,hj'⟩ := hs.lower
  refine ⟨U,V,⟨hs.top,hs.degree,⟨j,hj,hj'.trans_ne one_ne_zero⟩,hp,hV'⟩,?_,hv,
    ⟨i*z^16,by rw [he,map_mul,map_pow]⟩⟩
  exact (hs.coeff (by decide : 6 ≤ 7)).of_eq_zero (by
    unfold r; rw [ht',zero_mul,zero_mul])

theorem Model.frames [CharZero K] [CharP (ResidueField A) 17] (h : Model f g) :
    ∃ p q : Polynomial (ResidueField A), Far p q ∨ Near p q := by
  let _ := Good.closed_residue A
  obtain ⟨_,_,_,_,_,h',hf,hg,hs⟩ := h.reduce A
  rcases hs.shapes with ⟨df,dg⟩|⟨z,a,b,hz,ha,hb,rfl,rfl⟩
  · obtain ⟨_,_,he⟩ := h'.far hf hg df dg
    exact ⟨_,_,.inl he⟩
  obtain ⟨_,_,he⟩ := h'.near hf hg hz ha hb
  exact ⟨_,_,.inr he⟩

end J2.SevenPairs
