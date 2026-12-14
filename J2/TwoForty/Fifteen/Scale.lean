module

public import J2.TwoForty.Fifteen.Degree
public import J2.Good.Specialize

/-! # Common dilation and shear of the spectral equations -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

open Good

variable {b d v : K} {q : ℕ} {R : Polynomial K}

def zoom (d a : K) (P : Polynomial K) := C a * dilate d P

theorem zoom_degree (d a : K) (P : Polynomial K) : (zoom d a P).natDegree ≤ P.natDegree :=
  (natDegree_C_mul_le ..).trans (dilate_degree ..)

theorem zoom_coeff (d a : K) (P : Polynomial K) (i : ℕ) :
    (zoom d a P).coeff i = a*(P.coeff i*d^i) := by
  rw [zoom,coeff_C_mul,coeff_dilate]

theorem zoom_exact (hd : d ≠ 0) (ha : a ≠ 0) (hn : A.natDegree = n) :
    (zoom d a A).natDegree = n := by
  by_cases hx : A = 0
  · simp [zoom,hx] at hn ⊢;omega
  refine natDegree_eq_of_le_of_coeff_ne_zero ((zoom_degree ..).trans_eq hn) ?_
  rw [zoom_coeff,← hn,coeff_natDegree]
  exact mul_ne_zero ha (mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (pow_ne_zero _ hd))

theorem zoom_monic (hd : d ≠ 0) (he : A ≠ 0) (hn : A.natDegree = n) :
    (zoom d (A.leadingCoeff*d^n)⁻¹ A).Monic := by
  have hu := mul_ne_zero (leadingCoeff_ne_zero.mpr he) (pow_ne_zero n hd)
  rw [Monic.def,leadingCoeff,zoom_exact hd (inv_ne_zero hu) hn,zoom_coeff,
    show A.coeff n = A.leadingCoeff by rw [← hn,coeff_natDegree],inv_mul_cancel₀ hu]

theorem Spectrum.zoomed (h : Spectrum A B T D E F G J u L a c)
    (hd : d ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) :
    Spectrum (zoom d b A) (zoom d b B) (zoom d b T) (zoom d v D)
      (zoom d v E) (zoom d v F) (zoom d v G) (b*v*d^2*J) (u/d) (L/d) (a/d) c := by
  have hid (z : K) : C d * C (z/d) = C z := by rw [← map_mul,mul_div_cancel₀ _ hd]
  have h₀ := congrArg (dilate d) h.angle.eqn
  have h₁ := congrArg (dilate d) h.one
  have h₂ := congrArg (dilate d) h.two
  have h₃ := congrArg (dilate d) h.three
  have h₄ := congrArg (dilate d) h.four
  refine ⟨⟨by rw [zoom_exact hd hb rfl]; exact h.angle.da,
      by rw [zoom_exact hd hb rfl,zoom_exact hd hv rfl];exact h.angle.db,
      by simp [zoom_coeff,h.angle.za],by simp [zoom_coeff,h.angle.zb],
      mul_ne_zero (mul_ne_zero (mul_ne_zero hb hv) (pow_ne_zero _ hd)) h.angle.ne,?_⟩,
    ?_,?_,?_,?_,?_⟩
  · simp only [zoom,map_sub,map_mul,map_ofNat,derivative_mul,derivative_C,
      derivative_dilate,dilate_C,dilate_X,map_pow] at h₀ ⊢
    linear_combination C b*C v*C d*h₀
  · rw [zoom_coeff,zoom_coeff,h.value,pow_zero,pow_one]
    field_simp
  all_goals
    simp only [zoom,map_sub,map_mul,map_add,map_neg,map_ofNat,map_pow,derivative_mul,
      derivative_C,derivative_dilate,dilate_C] at h₁ h₂ h₃ h₄ ⊢
  · linear_combination C b*C v*C d*h₁-C b*C v*C d*C J*hid u
  · linear_combination C b*C v*C d*h₂+C b*C v*C d*C J*hid L
  · linear_combination C b*C v*C d*h₃-C b*C v*C d*C J*C c*hid a
  · linear_combination C b*C v*C d*h₄-C b*C v*C d*C J*hid a

theorem zoom_delta (d b : K) :
    (delta (zoom d b A) (zoom d b B) (zoom d b T)).natDegree ≤ (delta A B T).natDegree := by
  convert zoom_degree d (b^2) (delta A B T) using 2
  simp only [zoom,delta,map_sub,map_mul,map_ofNat,map_pow]
  ring

theorem Spectrum.shear (h : Spectrum A B T D E F G J u L a c) (v : K) :
    Spectrum A B T D (E-C v*A) (F-C v*B) (G-C v*T) J u L a c := by
  refine ⟨h.angle,h.value,?_,?_,?_,?_⟩
  all_goals simp only [map_sub,derivative_mul,derivative_C]
  · linear_combination h.one
  · linear_combination h.two
  · linear_combination h.three
  · linear_combination h.four

/-- After fixing q, every upper bound here is read directly from the slab. -/
structure Width (q : ℕ) (A B T D E F G : Polynomial K) : Prop where
  da : A.natDegree = 2*q
  dd : D.natDegree = 3*q
  db : B.natDegree = 5+q
  de : E.natDegree ≤ 5+2*q
  dt : T.natDegree ≤ 10
  df : F.natDegree ≤ 10+q
  dg : G.natDegree ≤ 15
  limit : (delta A B T).natDegree ≤ if q = 4 then 9 else 10

theorem Width.zoomed (h : Width q A B T D E F G)
    (hd : d ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) :
    Width q (zoom d b A) (zoom d b B) (zoom d b T) (zoom d v D)
      (zoom d v E) (zoom d v F) (zoom d v G) :=
  ⟨zoom_exact hd hb h.da,zoom_exact hd hv h.dd,zoom_exact hd hb h.db,
    (zoom_degree ..).trans h.de,(zoom_degree ..).trans h.dt,(zoom_degree ..).trans h.df,
    (zoom_degree ..).trans h.dg,(zoom_delta ..).trans h.limit⟩

theorem Width.shear (h : Width q A B T D E F G) (v : K) :
    Width q A B T D (E-C v*A) (F-C v*B) (G-C v*T) :=
  ⟨h.da,h.dd,h.db,(natDegree_sub_le ..).trans (max_le h.de
    ((natDegree_C_mul_le ..).trans (by rw [h.da];omega))),h.dt,
    (natDegree_sub_le ..).trans (max_le h.df ((natDegree_C_mul_le ..).trans (by rw [h.db];omega))),
    (natDegree_sub_le ..).trans (max_le h.dg ((natDegree_C_mul_le ..).trans (h.dt.trans (by decide)))),
    h.limit⟩

theorem Rows.width [CharZero K] {P Q : Plane K} (h : Rows r P Q J u L a c) (hr : r = 1 ∨ r = 3) :
    Width (5-r) (border P) (coeffX P 1) (coeffX P 2) (border Q) (coeffX Q 1) (coeffX Q 2)
      (coeffX Q 3) := by
  have he := h.big.bound (i := 1)
  have hf := h.big.bound (i := 2)
  refine ⟨h.small.degree.trans (Nat.mul_comm ..),h.big.degree.trans (Nat.mul_comm ..),
    h.middle.trans (by omega),by omega,h.small.box.right.horizontal_degree _,by omega,
    h.big.box.right.horizontal_degree _,?_⟩
  rcases hr with rfl|rfl <;> exact h.discriminant

end J2.TwoForty.Fifteen
