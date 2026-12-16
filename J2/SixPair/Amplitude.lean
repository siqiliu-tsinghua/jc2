module

public import J2.SixPair.Scale
public import J2.IntegralAxis.Translate
public import J2.GD.Approximate

/-! # Reading the physical amplitude before and after translation -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {f g l A B R : Polynomial K} {a b J u v w : K}
variable {O : ValuationSubring K}

theorem taylor_top {n : ℕ} (hd : A.degree ≤ n) (r : K) :
    (taylor r A).coeff n = A.coeff n := by
  rcases hd.eq_or_lt with hd | hd
  · have hh := natDegree_eq_of_degree_eq_some hd
    rw [← hh,← natDegree_taylor A r,coeff_natDegree,leadingCoeff_taylor,natDegree_taylor,coeff_natDegree]
  rw [coeff_eq_zero_of_degree_lt (by rwa [degree_taylor] : (taylor r A).degree < n),
    coeff_eq_zero_of_degree_lt hd]

variable [CharZero K]

theorem center_form (h : EndForm 2 3 6 1 A B u J)
    (hr : R.degree < 12) (hc : R.coeff 11 = v*A.coeff 12) (hd : A ∣ B-R) :
    ∃ A' B' R' : K[X], EndForm 2 3 6 1 A' B' u J ∧
      A'.coeff 11 = 0 ∧ R'.degree < 12 ∧ R'.coeff 11 = v*u^2 ∧ A' ∣ B'-R' := by
  obtain ⟨r,hz⟩ := IntegralAxis.kill_next (n := 11) h.da
  have hx (x : K) : taylorAlgHom r (C x) = C x := taylor_C r x
  have he := congrArg (taylorAlgHom r) h.eqn
  simp only [map_sub,map_mul,map_natCast,IntegralAxis.shift_derivative,hx] at he
  have ht := map_dvd (taylorAlgHom r) hd
  rw [map_sub] at ht
  have hh : R.degree ≤ ↑(11:ℕ) := by
    by_cases hR : R = 0
    · simp [hR]
    rw [degree_eq_natDegree hR] at hr ⊢
    exact_mod_cast (show R.natDegree ≤ 11 by
      have : R.natDegree < 12 := by exact_mod_cast hr
      omega)
  refine ⟨taylor r A,taylor r B,taylor r R,⟨(natDegree_taylor ..).trans h.da,
    (natDegree_taylor ..).trans h.db,?_,?_,by simp,by simp,he⟩,hz,
    by rwa [degree_taylor],(taylor_top hh r).trans (hc.trans (congrArg (v*·) h.leadA)),ht⟩
  · rw [taylor_top (degree_le_of_natDegree_le h.da.le),h.leadA]
  rw [taylor_top (degree_le_of_natDegree_le h.db.le),h.leadB]

theorem amplitude (h : EndForm 2 3 6 1 A B u J)
    (hr : R.degree < 12) (hc : R.coeff 11 = v*A.coeff 12) (hd : A ∣ B-R)
    (hu : u ≠ 0) (hj : J ≠ 0) :
    ∃ f g l : K[X], Pure f g (J/u^5) ∧ f.coeff 1 = 0 ∧ GD.Agree 8 (l*f) g ∧
      u*l.coeff 7 = v := by
  obtain ⟨A,B,R,h,hz,hr,hc,hd⟩ := center_form h hr hc hd
  obtain ⟨f,g,t⟩ := h.compress (q := 29) hj (by decide) (by decide) (by decide) rfl
  have ha := t.small.bracket t.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    t.bp h.da.le h.db.le (m := 3) (n := 2) (s := 29) rfl rfl h.eqn
  rw [Nat.cast_one,mul_one,← pow_add] at ha
  obtain ⟨l,hl⟩ := quotient_jet t.small.base 8 g
  refine ⟨f,g,l,⟨t.small.base,t.large.base,by simpa using t.small.low,by simpa using t.large.low,
    div_ne_zero hj (pow_ne_zero _ hu),ha⟩,?_,hl,?_⟩
  · have he := t.small.read t.bp (i := 1) (by decide)
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (pow_ne_zero _ hu)
  have ht := t.small.residue_coeff t.large h.da h.db (by decide) (d := 7) rfl t.bp
    (by decide) hr hd (l := l) (by rw [mul_comm]; exact hl.symm)
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination ht+hc

def Visible (O : ValuationSubring K) (J u v : K) : Prop :=
  Red O (29^7*v^29*u^6/J^7) (3^29)

variable [CharP (ResidueField O) 29]

theorem visible [IsAlgClosed K] (h : EndForm 2 3 6 1 A B u J)
    (hr : R.degree < 12) (hc : R.coeff 11 = v*A.coeff 12) (hd : A ∣ B-R)
    (hu : u ≠ 0) (hj : J ≠ 0) : Visible O J u v := by
  obtain ⟨f,g,l,hp,hz,ht,hv⟩ := amplitude h hr hc hd hu hj
  have he : 29^7*v^29*u^6/J^7 = (l.coeff 7)^29 * 29^7 / (J/u^5)^7 := by
    rw [← hv]
    field_simp
  rw [Visible,he]
  exact hp.invariant hz ht

omit [CharZero K] in
theorem three : (3:ResidueField O)^29 ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast Good.natCast_nonzero (K := ResidueField O) (p := 29)
    (by decide : 0 < 3) (by decide)

omit [CharZero K] in
theorem Visible.ne (h : Visible O J u v) : v ≠ 0 := by
  intro hv
  exact (show Red O _ _ from h).ne three (by simp [hv])

omit [CharZero K] in
theorem Visible.opposite (h : Visible O J u v) (h' : Visible O J w a)
    (hu : u ≠ 0) (he : v+a = 0) :
    ∃ t : ResidueField O, Red O (w/u) t ∧ t^6 = -1 := by
  have hv : a = -v := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  unfold Visible at h h'
  have hs : Red O ((w/u)^6) (-1) := by
    refine h'.neg.solve h three ?_ (by ring)
    rw [hv,div_pow,div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hu)]
    ring
  exact hs.root (by decide)

end J2.SixPair
