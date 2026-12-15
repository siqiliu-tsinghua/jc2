module

public import J2.Good.Primitive
public import J2.Good.Specialize

/-! # A monic rescaling with a surviving lower coefficient -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

/-- Choose a scale so that the transformed polynomial is monic and at
least one coefficient strictly below its top remains a unit. -/
structure Scaled (A : ValuationSubring K) (f : K[X]) (n : ℕ)
    (d : K) (F : Polynomial (ResidueField A)) : Prop where
  nd : d ≠ 0
  lead : f.coeff n ≠ 0
  red : RedPoly A (C ((f.coeff n)⁻¹*d^n)*Good.dilate d⁻¹ f) F
  top : F.coeff n = 1
  degree : F.natDegree = n
  lower : ∃ i < n, F.coeff i = 1

theorem rescale_coeff (hd : d ≠ 0) (hi : i ≤ n) (f : K[X]) (a : K) :
    (C (a*d^n)*Good.dilate d⁻¹ f).coeff i = f.coeff i*a*d^(n-i) := by
  rw [coeff_C_mul,coeff_dilate,inv_pow,show d^n = d^(n-i)*d^i by
    rw [← pow_add,Nat.sub_add_cancel hi]]
  field_simp

theorem scaled [IsAlgClosed K] (A : ValuationSubring K) (hf : f.natDegree = n)
    (hn : f ≠ C (f.coeff n)*X^n) : ∃ d F, Scaled A f n d F := by
  have ha : f.coeff n ≠ 0 := by
    rw [← hf,coeff_natDegree,leadingCoeff_ne_zero]
    intro he
    simp [he] at hn
  let x (i : Fin n) := f.coeff i*(f.coeff n)⁻¹
  let w (i : Fin n) := n-i.val
  have hv : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hn
    ext i
    rw [coeff_C_mul_X_pow]
    split
    · subst i; rfl
    rename_i hi
    rcases lt_or_gt_of_ne hi with h'|h'
    · exact (mul_eq_zero.mp (h ⟨i,h'⟩)).resolve_right (inv_ne_zero ha)
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨d,hd,hw,i,hi⟩ := weighted A x w (fun i => Nat.sub_pos_of_lt i.isLt) hv
  let g := C ((f.coeff n)⁻¹*d^n)*Good.dilate d⁻¹ f
  have hg : g.natDegree ≤ n := (natDegree_C_mul_le ..).trans ((dilate_degree ..).trans hf.le)
  have ht : g.coeff n = 1 := by
    rw [show g = _ from rfl,rescale_coeff hd le_rfl,Nat.sub_self,pow_zero,mul_one,
      mul_inv_cancel₀ ha]
  obtain ⟨F,hF⟩ := RedPoly.of_integral (A := A) (f := g) (by
    intro j
    rcases lt_trichotomy j n with h|rfl|h
    · rw [show g = _ from rfl,rescale_coeff hd h.le]
      exact hw ⟨j,h⟩
    · rw [ht]; exact A.one_mem
    rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt h)]
    exact A.zero_mem)
  have he : F.coeff n = 1 := (hF.coeff _).eq (Red.one A) ht
  refine ⟨_,_,hd,ha,hF,he,le_antisymm (hF.degree hg)
    (le_natDegree_of_ne_zero (he.trans_ne one_ne_zero)),i,i.isLt,?_⟩
  apply (hF.coeff _).eq (Red.one A)
  rw [show g = _ from rfl,rescale_coeff hd i.isLt.le]
  exact hi

theorem Red.small_of_power (h : Red A (d^n) 0) (hn : 0 < n) : Red A d 0 := by
  obtain ⟨t,ht,h₀⟩ := h.root hn
  rwa [eq_zero_of_pow_eq_zero h₀] at ht

theorem Scaled.coeff (h : Scaled A f n d F) (hi : i ≤ n) :
    Red A (f.coeff i*(f.coeff n)⁻¹*d^(n-i)) (F.coeff i) := by
  rw [← rescale_coeff h.nd hi]
  exact h.red.coeff _

theorem Scaled.far (h : Scaled A f n d F) (hf : RedPoly A f G) (hg : G.natDegree < n)
    (hn : G ≠ 0) : Red A d 0 := by
  have hu := (h.coeff hg.le).mul (hf.coeff n)
  rw [coeff_eq_zero_of_natDegree_lt hg,mul_zero,
    show f.coeff G.natDegree*(f.coeff n)⁻¹*d^(n-G.natDegree)*f.coeff n =
      f.coeff G.natDegree*d^(n-G.natDegree) by have := h.lead; field_simp] at hu
  have hg' : G.coeff G.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  exact Red.small_of_power (n := n-G.natDegree)
    (hu.solve (hf.coeff _) hg' rfl (mul_zero _)) (by omega)

theorem Scaled.near {a : ResidueField A} (h : Scaled A f n d F) (hf : RedPoly A f (C a*X^n)) (ha : a ≠ 0) :
    Red A d⁻¹ 0 := by
  obtain ⟨i,hi,he⟩ := h.lower
  have hu := (h.coeff hi.le).mul (hf.coeff n)
  rw [he,coeff_C_mul_X_pow,ite_eq_left rfl,one_mul,show f.coeff i*(f.coeff n)⁻¹*d^(n-i)*f.coeff n =
    f.coeff i*d^(n-i) by have := h.lead; field_simp] at hu
  have hv := hf.coeff i
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)] at hv
  exact Red.small_of_power (n := n-i) (hv.solve hu ha (by
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ h.nd,one_pow,mul_one]) (mul_zero _)) (by omega)

theorem RedPoly.far (hg : RedPoly A g G) (hdeg : g.natDegree ≤ m)
    (hd : Red A d 0) (hn : d ≠ 0) :
    RedPoly A (C (d^m)*Good.dilate d⁻¹ g) (C (G.coeff m)*X^m) := by
  apply of_coeff
  intro i
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy i m with hi|rfl|hi
  · rw [ite_eq_right hi.ne,← one_mul (d^m),rescale_coeff hn hi.le,mul_one]
    simpa only [zero_pow (Nat.sub_pos_of_lt hi).ne',mul_zero] using
      (hg.coeff i).mul (hd.pow (m-i))
  · rw [ite_eq_left rfl,← one_mul (d^i),rescale_coeff hn le_rfl,Nat.sub_self,pow_zero,mul_one,mul_one]
    exact hg.coeff _
  rw [ite_eq_right hi.ne',coeff_C_mul,coeff_dilate,coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi),
    zero_mul,mul_zero]
  exact Red.zero A

/-- A small scale kills all terms above any surviving coefficient,
even after renormalizing by an arbitrary scalar. -/
theorem RedPoly.near (hg : RedPoly A g G) (hm : G.coeff m ≠ 0) (hd : Red A d 0)
    (hp : RedPoly A (C b*Good.dilate d g) R) : R.natDegree ≤ m := by
  have h := hp.coeff m
  rw [coeff_C_mul,coeff_dilate,mul_left_comm] at h
  have hb := h.divide (hg.coeff m) hm _ rfl
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hv := ((hg.coeff i).mul hb).mul (hd.pow (i-m))
  rw [zero_pow (Nat.sub_pos_of_lt hi).ne',mul_zero] at hv
  apply (hp.coeff _).eq hv
  rw [coeff_C_mul,coeff_dilate,show d^i = d^m*d^(i-m) by rw [← pow_add,Nat.add_sub_of_le hi.le]]
  ring

end J2.Good
