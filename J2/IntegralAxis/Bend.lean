module

public import J2.IntegralAxis.Fold
public import J2.OneForty.Shift

/-! # Quadratic and cubic changes of the first coordinate at an integral terminal slope -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Residue TwoRoots

variable {K : Type*} [Field K] {P : Plane K} {R : Polynomial K}
    {e p m E n : ℕ} {a t b : K}

def position (p : ℕ) (a t b : K) :=
  x K^p*y K + C a + C t*x K + C b*x K^2

structure Bend (p : ℕ) (a t b : K) (R : Polynomial K) : Prop where
  degree : R.natDegree = p
  ray : ∃ (c : K) (V : Plane K), c ≠ 0 ∧ border V = Polynomial.C c*Polynomial.X ∧
    embed K V + atPair (base K) ((X₀ K)⁻¹*embed K (position p a t b)) (embed K V) (along R) =
      (X₀ K)⁻¹^p

def near (a t b : K) := OneForty.near 0 t b ∘ center a

theorem Bend.bound (h : Bend p a t b R) (ha : a ≠ 0) (hp : 0 < p)
    (hl : Level (dir 1 1) P E) (hg : Grid P (p-1) p E) (he : E = p*n+e)
    (ht : Bound (inward p 1) (near a t b P) (-((p:ℤ)*n))) :
    Bound (axis 0) (fold R (chart p E P)) e := by
  obtain ⟨c,V,hc,hV,hv⟩ := h.ray
  refine fold_bound (by simpa [Level] using hl) hg hp ha hc ?_ hV hv he ?_
  · simp [position,border_x,hp.ne']
  rw [← Nat.cast_mul] at ht
  have hh := zoom_eq (a := p) (b := 1) ht
  refine ⟨reindex (inward p 1) (-(↑(p*n:ℕ):ℤ)) 1 (near a t b P),?_⟩
  rw [Nat.cast_one] at hh
  rw [← hh,zoom,near,Function.comp_apply,OneForty.near,center]
  simp only [position,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,map_pow,
    map_zero,add_zero,pow_one]
  congr 2
  ring

def quad (a t : K) :=
  (Polynomial.C a⁻¹*(Polynomial.X-Polynomial.C t))^2

def cube (a t b : K) :=
  (Polynomial.C a⁻¹*(Polynomial.X-Polynomial.C t))^3 -
    Polynomial.C (3*b*a⁻¹)*(Polynomial.C a⁻¹*(Polynomial.X-Polynomial.C t))

variable [CharZero K]

theorem quadratic (ha : a ≠ 0) (t : K) : Bend 2 a t 0 (quad a t) := by
  let D := C a⁻¹*y K
  let V := -2*D-x K^2*D^2
  refine ⟨?_,(-2*a⁻¹),V,mul_ne_zero (by norm_num) (inv_ne_zero ha),?_,?_⟩
  · rw [quad,Polynomial.natDegree_pow,Polynomial.natDegree_C_mul (inv_ne_zero ha),
      Polynomial.natDegree_X_sub_C]
  · simp [V,D,border_x,map_ofNat]
    ring
  have hx := sx_ne K
  have hn := (map_ne_zero_iff (base K) (base K).injective).mpr ha
  simp only [V,D,position,quad,X₀,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat,at_C,at_x,
    along_X,along_C,map_zero,zero_mul,add_zero,show ∀ r : K, embed K (C r) = base K r from fun _ => rfl,
    map_inv₀]
  field_simp
  ring

theorem cubic (ha : a ≠ 0) (t b : K) : Bend 3 a t b (cube a t b) := by
  let D := C a⁻¹*y K
  let H := C a⁻¹*(C b+x K*y K)
  let V := -3*D-3*x K^2*H*D-x K^3*H^3
  refine ⟨?_,(-3*a⁻¹),V,mul_ne_zero (by norm_num) (inv_ne_zero ha),?_,?_⟩
  · rw [cube,Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
      Polynomial.natDegree_pow,Polynomial.natDegree_C_mul (inv_ne_zero ha),
      Polynomial.natDegree_X_sub_C]
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le ..) ?_
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_C_mul (inv_ne_zero ha),
      Polynomial.natDegree_X_sub_C]
    decide
  · simp [V,D,H,border_x,map_ofNat]
    ring
  have hx := sx_ne K
  have hn := (map_ne_zero_iff (base K) (base K).injective).mpr ha
  simp only [V,D,H,position,cube,X₀,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat,at_C,at_x,
    along_X,along_C,show ∀ r : K, embed K (C r) = base K r from fun _ => rfl,map_inv₀]
  field_simp
  ring

end J2.IntegralAxis
