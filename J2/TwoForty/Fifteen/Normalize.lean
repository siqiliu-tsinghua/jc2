module

public import J2.TwoForty.Fifteen.Scale
public import J2.Discriminant.Quadratic.Shape
public import J2.Discriminant.Quartic.Shape

/-! # Fixing the penultimate companion coefficient and the free shear -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

open GD Good Check
variable {d b v : K} {q : ℕ} {R : Polynomial K}

def normalize (d : K) (n : ℕ) (P : Polynomial K) := zoom d (d^n)⁻¹ P

theorem normalize_monic (hd : d ≠ 0) (hp : A.Monic) (he : A.natDegree = n) :
    (normalize d n A).Monic := by
  simpa [normalize,hp.leadingCoeff] using zoom_monic hd hp.ne_zero he

theorem normalize_theta (d : K) (m n j k : ℕ) (A R : Polynomial K) :
    theta m n (normalize d j A) (normalize d k R) =
      C (d^(j+k))⁻¹*dilate d (theta m n A R) := by
  simp only [normalize,zoom,theta_eq,pow_add,mul_inv,map_mul,map_sub,map_natCast,
    derivative_mul,derivative_C,derivative_dilate,dilate_X]
  ring

theorem dilate_companion (hd : d ≠ 0) (h : Companion q A D R) :
    Companion q (normalize d (2*q) A) (normalize d (3*q) D) (normalize d q R) := by
  refine ⟨normalize_monic hd h.monic h.degree,zoom_exact hd
    (inv_ne_zero (pow_ne_zero _ hd)) h.degree,?_,?_⟩
  · rw [normalize_theta,show 2*q+q = 3*q by omega]
    have ht := congrArg (dilate d) h.first
    simp only [map_sub,map_mul,map_ofNat,map_natCast] at ht
    simp only [normalize,zoom,show 3*q = 2*q+q by omega,pow_add,mul_inv,map_mul]
    linear_combination C (d^(2*q))⁻¹*C (d^q)⁻¹*ht
  · rw [normalize_theta]
    have ht := congrArg (dilate d) h.second
    simp only [map_sub,map_mul,map_ofNat,map_natCast,map_pow] at ht
    simp only [normalize,zoom,show 3*q = q+q+q by omega,show 2*q = q+q by omega,pow_add,mul_inv,map_mul]
    linear_combination C (d^q)⁻¹^4*ht

theorem orientation (h : Companion q A D R) (hq : q = 2 ∨ q = 4)
    (ha : A.Monic) (hd : D.Monic) (da : A.natDegree = 2*q) (dd : D.natDegree = 3*q)
    (he : Angle A D J) [CharZero K] : R.coeff (q-1) ≠ 0 := by
  let V : ℕ → Polynomial K := fun i => if i = 0 then A else if i = 1 then D else R
  have hs := Companion.tables (V := V) h (by omega) ha hd da dd he.za he.zb
  have hn : value (cells V) (label 1) ≠ 0 :=
    (cells_read V (i := 1) (t := 0) (by decide) (by decide)).trans_ne he.first_ne
  have hx := cells_read V (i := q-1) (t := 2) (by decide) (by omega)
  rcases hq with rfl|rfl
  · exact hx.symm.trans_ne (Discriminant.Quadratic.nonzero hs hn)
  · exact hx.symm.trans_ne (Discriminant.Quartic.nonzero hs hn)

/-- A normalized solution in the physical V coordinate. -/
structure Normal (q : ℕ) (A D R B E T F G : Polynomial K) (J u L a c : K) : Prop where
  ma : A.Monic
  md : D.Monic
  companion : Companion q A D R
  scale : R.coeff (q-1) = 1
  shear : E.coeff (2*q) = 0
  width : Width q A B T D E F G
  source : Spectrum A B T D E F G J u L a c

def HasNormal (K : Type*) [Field K] (q : ℕ) : Prop :=
  ∃ (A D R B E T F G : Polynomial K) (J u L a c : K), Normal q A D R B E T F G J u L a c

variable [CharZero K]

theorem normalize_pair (h : Spectrum A B T D E F G J u L a c) (w : Width q A B T D E F G)
    (hq : q = 2 ∨ q = 4) (ha : A.Monic) (hd : D.Monic) : HasNormal K q := by
  obtain ⟨R,hr⟩ := h.angle.companion ha hd w.da
  let x := R.coeff (q-1)
  have hx : x ≠ 0 := orientation hr hq ha hd w.da w.dd h.angle
  have hu : (normalize x q R).coeff (q-1) = 1 := by
    rw [normalize,zoom_coeff,show R.coeff (q-1) = x from rfl,← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ q),inv_mul_cancel₀ (pow_ne_zero _ hx)]
  have ha' := normalize_monic hx ha w.da
  have hf := inv_ne_zero (pow_ne_zero (2*q) hx)
  have hg := inv_ne_zero (pow_ne_zero (3*q) hx)
  let z := (normalize x (3*q) E).coeff (2*q)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ha',normalize_monic hx hd w.dd,dilate_companion hx hr,
    hu,?_,(w.zoomed hx hf hg).shear z,(h.zoomed hx hf hg).shear z⟩
  have he : (normalize x (2*q) A).coeff (2*q) = 1 := by
    simpa only [show (normalize x (2*q) A).natDegree = 2*q from zoom_exact hx hf w.da] using
      ha'.coeff_natDegree
  unfold normalize at he
  rw [coeff_sub,coeff_C_mul,he,mul_one]
  exact sub_self z

theorem Rows.normal {P Q : Plane K} (h : Rows r P Q J u L a c) (hr : r = 1 ∨ r = 3) :
    HasNormal K (5-r) := by
  have hs := h.spectrum
  have w := h.width hr
  have hA := zoom_monic one_ne_zero hs.angle.na w.da
  have hD := zoom_monic one_ne_zero hs.angle.nb w.dd
  have hx := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hs.angle.na)
    (pow_ne_zero (2*(5-r)) one_ne_zero))
  have hy := inv_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hs.angle.nb)
    (pow_ne_zero (3*(5-r)) one_ne_zero))
  exact normalize_pair (hs.zoomed one_ne_zero hx hy) (w.zoomed one_ne_zero hx hy)
    (by omega) hA hD

end J2.TwoForty.Fifteen
