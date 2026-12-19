module

public import J2.ThreeEightyFour.AtlasMidpoint
public import J2.TwoForty.Fifteen.Table

/-! # Monic angular pair and the common normalization for the orbit of width seventeen thirteenths -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas.Thirteen
open Polynomial Discriminant TwoForty.Fifteen

variable {K : Type*} [Field K] {A B T D E F G R : Polynomial K} {J u L a c : K}
  {d b v : K} {q : ℕ}

structure Extent (q : ℕ) (A B T D E F G : Polynomial K) : Prop where
  da : A.natDegree = 2*q
  dd : D.natDegree = 3*q
  db : B.natDegree = 8+q
  de : E.natDegree ≤ 8+2*q
  dt : T.natDegree ≤ 16
  df : F.natDegree ≤ 16+q
  dg : G.natDegree ≤ 24
  limit : (delta A B T).natDegree ≤ 15

theorem Extent.zoomed (h : Extent q A B T D E F G)
    (hd : d ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) :
    Extent q (zoom d b A) (zoom d b B) (zoom d b T) (zoom d v D)
      (zoom d v E) (zoom d v F) (zoom d v G) :=
  ⟨zoom_exact hd hb h.da,zoom_exact hd hv h.dd,zoom_exact hd hb h.db,
    (zoom_degree ..).trans h.de,(zoom_degree ..).trans h.dt,(zoom_degree ..).trans h.df,
    (zoom_degree ..).trans h.dg,(zoom_delta ..).trans h.limit⟩

theorem Extent.shear (h : Extent q A B T D E F G) (v : K) :
    Extent q A B T D (E-C v*A) (F-C v*B) (G-C v*T) :=
  ⟨h.da,h.dd,h.db,(natDegree_sub_le ..).trans (max_le h.de
    ((natDegree_C_mul_le ..).trans (by rw [h.da];omega))),h.dt,
    (natDegree_sub_le ..).trans (max_le h.df ((natDegree_C_mul_le ..).trans (by rw [h.db];omega))),
    (natDegree_sub_le ..).trans (max_le h.dg ((natDegree_C_mul_le ..).trans (h.dt.trans (by decide)))),
    h.limit⟩

/-- A normalized solution in the physical V coordinate. -/
structure Standard (q : ℕ) (A D R B E T F G : Polynomial K) (J u L a c : K) : Prop where
  ma : A.Monic
  md : D.Monic
  companion : Companion q A D R
  scale : R.coeff (q-1) = 1
  shear : E.coeff (2*q) = 0
  width : Extent q A B T D E F G
  source : Spectrum A B T D E F G J u L a c

def HasStandard (K : Type*) [Field K] (q : ℕ) : Prop :=
  ∃ (A D R B E T F G : Polynomial K) (J u L a c : K), Standard q A D R B E T F G J u L a c

variable [CharZero K]

theorem standardize (h : Spectrum A B T D E F G J u L a c) (w : Extent q A B T D E F G)
    (hq : q = 4) (ha : A.Monic) (hd : D.Monic) : HasStandard K q := by
  obtain ⟨R,hr⟩ := h.angle.companion ha hd w.da
  let x := R.coeff (q-1)
  have hx : x ≠ 0 := orientation hr (.inr hq) ha hd w.da w.dd h.angle
  have hu : (TwoForty.Fifteen.normalize x q R).coeff (q-1) = 1 := by
    rw [TwoForty.Fifteen.normalize,zoom_coeff,show R.coeff (q-1) = x from rfl,← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ q),inv_mul_cancel₀ (pow_ne_zero _ hx)]
  have ha' := normalize_monic hx ha w.da
  have hf := inv_ne_zero (pow_ne_zero (2*q) hx)
  have hg := inv_ne_zero (pow_ne_zero (3*q) hx)
  let z := (TwoForty.Fifteen.normalize x (3*q) E).coeff (2*q)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ha',normalize_monic hx hd w.dd,dilate_companion hx hr,
    hu,?_,(w.zoomed hx hf hg).shear z,(h.zoomed hx hf hg).shear z⟩
  have he : (TwoForty.Fifteen.normalize x (2*q) A).coeff (2*q) = 1 := by
    simpa only [show (TwoForty.Fifteen.normalize x (2*q) A).natDegree = 2*q from zoom_exact hx hf w.da] using
      ha'.coeff_natDegree
  unfold TwoForty.Fifteen.normalize at he
  rw [coeff_sub,coeff_C_mul,he,mul_one]
  exact sub_self z


theorem normal (h : System q A B T D E F G a c L u J)
    (hq : q = 4) : HasStandard K q := by
  have hs := h.spectrum
  have w : Extent q A B T D E F G :=
    ⟨h.da,h.dd,h.middle.trans (by omega),h.de.trans (by omega),h.dc.le,
      h.df.trans (by omega),h.dg,by subst q; exact h.short⟩
  have hA := zoom_monic one_ne_zero hs.angle.na w.da
  have hD := zoom_monic one_ne_zero hs.angle.nb w.dd
  have hx := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hs.angle.na)
    (pow_ne_zero (2*q) one_ne_zero))
  have hy := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hs.angle.nb)
    (pow_ne_zero (3*q) one_ne_zero))
  exact standardize (hs.zoomed one_ne_zero hx hy) (w.zoomed one_ne_zero hx hy)
    hq hA hD

end J2.ThreeEightyFour.Atlas.Thirteen
