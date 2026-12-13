module

public import J2.Local.Slide

/-! # Accumulating translations by a polynomial in the first variable -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {W P Q : Plane K} {n m l : ℕ} {w : Weight} {R : ℤ}

structure Offset (W : Plane K) (n : ℕ) : Prop where
  flat : Bound (axis 1) W 0
  degree : Bound (axis 0) W n

def slide (W : Plane K) : Plane K →ₐ[K] Plane K := subst (x K) (y K+W)

theorem slide_zero (P : Plane K) : slide 0 P = P := by simp [slide]

theorem Offset.zero (n : ℕ) : Offset (0:Plane K) n := ⟨bound_zero _ _,bound_zero _ _⟩

theorem Offset.add_term (h : Offset W n) (hl : l ≤ n) (z : K) :
    Offset (W+C z * x K^l) n := by
  constructor
  · exact h.flat.add ((((bound_x K _).pow l).C_mul z).mono (by simp [axis]))
  · exact h.degree.add ((((bound_x K _).pow l).C_mul z).mono (by simpa))

theorem Offset.exponents (h : Offset W n) {d : Exponent} (hd : d ∈ W.support) :
    d 0 ≤ n ∧ d 1 = 0 := by
  have hx := h.degree _ hd
  have hy := h.flat _ hd
  rw [wt_axis] at hx hy
  omega

theorem Offset.partial (h : Offset W n) : pderiv 1 W = 0 := by
  by_contra hh
  obtain ⟨d,hd⟩ := support_nonempty.mpr hh
  have := h.flat.partial 1 d hd
  rw [wt_axis,axis_self] at this
  omega

theorem Offset.compose [CharZero K] (h : Offset W n) (l : ℕ) (z : K) (P : Plane K) :
    slide (W+C z*x K^l) P = subst (x K) (shiftY l z) (slide W P) := by
  rw [slide,slide,subst_subst,subst_x,map_add,subst_y,subst_of_pderiv_one_zero h.partial]
  rw [shiftY,add_right_comm,add_assoc]

theorem Offset.source (h : Offset W n) {E F : ℤ} :
    localJac E F (slide W P) (slide W Q) = slide W (localJac E F P Q) := by
  rw [slide,localJac_subst_y,map_add,h.partial,add_zero,y,pderiv_X_self,mul_one]

theorem Offset.bound (h : Offset W n) (hs : 0 ≤ w 0) (hw : n*w 0 ≤ w 1) :
    Bound w (y K+W) (w 1) := by
  apply (bound_y _ _).add
  intro d hd
  obtain ⟨hx,hy⟩ := h.exponents hd
  rw [wt_pair,hy,Nat.cast_zero,zero_mul,add_zero]
  exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hx) hs).trans hw

theorem Offset.vertex (h : Offset W n) (hp : Bound (axis 1) P m)
    (hm : idx 0 m ∈ P.support) : idx 0 m ∈ (slide W P).support := by
  have hv : Bound (axis 1) (y K+W) (axis 1 1) :=
    (bound_y K _).add (h.flat.mono (by simp))
  have hh : face (axis 1) m (slide W P) = face (axis 1) m P := by
    rw [slide,hp.face_subst (bound_x _ _) hv,map_add,h.flat.face_zero (by simp),
      add_zero,(isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,
      (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,subst_id]
  have hx : idx 0 m ∈ (face (axis 1) m P).support := mem_face_iff.mpr ⟨hm,by simp⟩
  rw [← hh] at hx
  exact (mem_face_iff.mp hx).1

theorem Offset.lead (h : Offset W n) :
    ∃ a : K, face (dir 1 n) n W = C a*x K^n := by
  by_cases hz : face (dir 1 n) n W = 0
  · exact ⟨0,by rw [hz,map_zero,zero_mul]⟩
  have hm : MonoAt (face (dir 1 n) n W) n 0 := by
    apply monoAt_of_unique hz
    intro d hd
    obtain ⟨hd,he⟩ := mem_face_iff.mp hd
    obtain ⟨_,hy⟩ := h.exponents hd
    rw [wt_dir,hy,mul_one,Nat.cast_zero,zero_mul,add_zero] at he
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right,hy])
  obtain ⟨c,_,he⟩ := hm
  exact ⟨c,by rwa [pow_zero,mul_one] at he⟩

end J2
