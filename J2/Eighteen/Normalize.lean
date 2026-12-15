module

public import J2.Eighteen.Degree
public import J2.TwoForty.Fifteen.Table

/-! # Normalizing the quadratic and cubic on the 17/13 chart -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G R : K[X]} {J u L a c d b v : K}

open TwoForty.Fifteen

/-- Bounds on the 17/13 direction after the return. -/
structure Profile (A B T D E F G : Polynomial K) : Prop where
  da : A.natDegree = 4
  dd : D.natDegree = 6
  db : B.natDegree = 8
  de : E.natDegree ≤ 10
  dt : T.natDegree ≤ 12
  df : F.natDegree ≤ 14
  dg : G.natDegree ≤ 18
  limit : (delta A B T).natDegree ≤ 12

theorem Profile.zoomed (h : Profile A B T D E F G)
    (hd : d ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) :
    Profile (zoom d b A) (zoom d b B) (zoom d b T) (zoom d v D)
      (zoom d v E) (zoom d v F) (zoom d v G) :=
  ⟨zoom_exact hd hb h.da,zoom_exact hd hv h.dd,zoom_exact hd hb h.db,
    (zoom_degree ..).trans h.de,(zoom_degree ..).trans h.dt,(zoom_degree ..).trans h.df,
    (zoom_degree ..).trans h.dg,(zoom_delta ..).trans h.limit⟩

theorem Profile.shear (h : Profile A B T D E F G) (v : K) :
    Profile A B T D (E-C v*A) (F-C v*B) (G-C v*T) :=
  ⟨h.da,h.dd,h.db,(natDegree_sub_le ..).trans (max_le h.de
    ((natDegree_C_mul_le ..).trans (by rw [h.da];omega))),h.dt,
    (natDegree_sub_le ..).trans (max_le h.df ((natDegree_C_mul_le ..).trans (by rw [h.db];omega))),
    (natDegree_sub_le ..).trans (max_le h.dg ((natDegree_C_mul_le ..).trans (h.dt.trans (by decide)))),
    h.limit⟩

theorem Rows.profile [CharZero K] {P Q : Plane K} (h : Rows 4 P Q J u L a c) :
    Profile (border P) (coeffX P 1) (coeffX P 2) (border Q) (coeffX Q 1) (coeffX Q 2)
      (coeffX Q 3) := by
  have he := h.big.bound (i := 1)
  have hf := h.big.bound (i := 2)
  refine ⟨h.small.degree,h.big.degree,
    h.middle.trans (by omega),by omega,h.small.box.right.horizontal_degree _,by omega,
    h.big.box.right.horizontal_degree _,?_⟩
  exact h.discriminant

/-- A normalized solution in the physical V coordinate. -/
structure Standard (A D R B E T F G : Polynomial K) (J u L a c : K) : Prop where
  ma : A.Monic
  md : D.Monic
  companion : Companion 2 A D R
  scale : R.coeff (2-1) = 1
  shear : E.coeff 4 = 0
  width : Profile A B T D E F G
  source : Spectrum A B T D E F G J u L a c

def HasStandard (K : Type*) [Field K] : Prop :=
  ∃ (A D R B E T F G : Polynomial K) (J u L a c : K), Standard A D R B E T F G J u L a c

variable [CharZero K]

theorem standardize (h : Spectrum A B T D E F G J u L a c) (w : Profile A B T D E F G)
    (ha : A.Monic) (hd : D.Monic) : HasStandard K := by
  obtain ⟨R,hr⟩ := h.angle.companion (q := 2) ha hd w.da
  let x := R.coeff (2-1)
  have hx : x ≠ 0 := orientation hr (Or.inl rfl) ha hd w.da w.dd h.angle
  have hu : (normalize x 2 R).coeff (2-1) = 1 := by
    rw [TwoForty.Fifteen.normalize,zoom_coeff,show R.coeff (2-1) = x from rfl,← pow_succ',
      Nat.sub_add_cancel (by decide : 1 ≤ 2),inv_mul_cancel₀ (pow_ne_zero _ hx)]
  have ha' := normalize_monic hx ha w.da
  have hf := inv_ne_zero (pow_ne_zero 4 hx)
  have hg := inv_ne_zero (pow_ne_zero 6 hx)
  let z := (normalize x 6 E).coeff 4
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ha',normalize_monic hx hd w.dd,dilate_companion hx hr,
    hu,?_,(w.zoomed hx hf hg).shear z,(h.zoomed hx hf hg).shear z⟩
  have he : (normalize x 4 A).coeff 4 = 1 := by
    simpa only [show (normalize x 4 A).natDegree = 4 from zoom_exact hx hf w.da] using
      ha'.coeff_natDegree
  unfold TwoForty.Fifteen.normalize at he
  rw [coeff_sub,coeff_C_mul,he,mul_one]
  exact sub_self z

theorem Rows.standard {P Q : Plane K} (h : Rows 4 P Q J u L a c) :
    HasStandard K := by
  have hs := h.spectrum
  have w := h.profile
  have hA := zoom_monic one_ne_zero hs.angle.na w.da
  have hD := zoom_monic one_ne_zero hs.angle.nb w.dd
  have hx := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hs.angle.na)
    (pow_ne_zero 4 one_ne_zero))
  have hy := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hs.angle.nb)
    (pow_ne_zero 6 one_ne_zero))
  exact standardize (hs.zoomed one_ne_zero hx hy) (w.zoomed one_ne_zero hx hy)
    hA hD

end J2.Eighteen
