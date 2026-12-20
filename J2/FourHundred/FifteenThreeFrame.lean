module

public import J2.FourHundred.FifteenThreeTurn

/-! # Matching the affine part of the displacement at the heavy point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem sum_shift (f g : K[X]) (P : Plane K) :
    translateY f (translateY g P) = translateY (f+g) P := by
  simp [translateY,subst_subst,subst_along,add_assoc]

omit [CharZero K] [IsAlgClosed K] in
theorem affine (f : K[X]) : ∃ g v : K[X], g.natDegree ≤ 1 ∧ f = g+X^2*v := by
  have hd := natDegree_modByMonic_lt f (monic_X_pow 2) (by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at this
    omega)
  rw [natDegree_X_pow] at hd
  exact ⟨_,_,Nat.le_of_lt_succ hd,(modByMonic_add_div f _).symm⟩

omit [CharZero K] [IsAlgClosed K] in
theorem ordinary_shift (h : Bound (dir 1 1) P ↑n) (hg : g.natDegree ≤ 1) :
    Bound (dir 1 1) (translateY g P) ↑n :=
  h.subst (bound_x K _) ((bound_y K _).add (along_degree hg _))

omit [CharZero K] [IsAlgClosed K] in
theorem preserve {a b : ℕ} {d : ℤ} (h : Bound (inward a b) P d)
    (h₁ : a ≤ 2*b) (f : K[X]) : Bound (inward a b) (translateY (X^2*f) P) d := by
  apply h.subst (bound_x _ _)
  apply (bound_y _ _).add
  rw [map_mul,map_pow,along_X]
  exact (((bound_x K (inward a b)).pow 2).mul (nonpos (along f) a b)).mono (by
    simp [inward]; omega)

omit [CharZero K] [IsAlgClosed K] in
theorem centre_bound (h : Bound (inward 5 4) P (-((↑(5:ℕ):ℤ)*↑(15*m:ℕ))))
    (hc : Bound (inward 3 5) (focus 5 4 (15*m) P) (-((↑(3:ℕ):ℤ)*↑(7*m:ℕ)))) :
    Bound (inward 7 5) P (-↑(99*m:ℕ)) := by
  intro d hd
  have hh := h d hd
  rw [wt_inward] at hh ⊢
  obtain ⟨i,hi⟩ : ∃ i : ℕ, 5*(15*m)+i = 4*d 0+5*d 1 := by
    exact Nat.exists_eq_add_of_le (by omega) |>.imp fun _ e => e.symm
  have hn : entry (focus 5 4 (15*m) P) i (d 1) ≠ 0 := by
    rw [h.focus_read (by decide) hi]
    exact MvPolynomial.mem_support_iff.mp (by rwa [idx_eta])
  have he := hc _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at he
  omega

theorem Fourth.centre_bound (h : Fourth P Q U V f L) :
    Bound (inward 7 5) U (-297) ∧ Bound (inward 7 5) V (-495) := by
  have hc := h.sheet.chart 0 h.orbit.order_zero (by decide)
  simp [center] at hc
  have ht := tip hc
  exact ⟨FifteenThree.centre_bound (m:=3) h.tie.first ht.first,
    FifteenThree.centre_bound (m:=5) h.tie.second ht.second⟩

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_along (p : K[X]) (m n : ℕ) :
    zoom m n (along p) = along (expand K n p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial,zoom]

def liftShift (f : K[X]) := X^3*expand K 4 f

omit [CharZero K] [IsAlgClosed K] in
theorem move_focus (h : Bound (inward 5 4) P (-((↑(5:ℕ):ℤ)*↑m))) (f : K[X]) :
    focus 5 4 m (translateY (X^2*f) P) = translateY (liftShift f) (focus 5 4 m P) := by
  have hv : zoom 5 4 (translateY (X^2*f) P) =
      translateY (liftShift f) (zoom 5 4 P) := by
    have he := zoom_along f 5 4
    rw [zoom] at he
    simp only [zoom,translateY,subst_subst,map_add,subst_y,he,map_pow,subst_x,map_mul,
      liftShift,along_X]
    ring_nf
  rw [Axis.zoom_row (preserve h (by decide) f),Axis.zoom_row h,map_mul] at hv
  simp only [translateY,map_pow,subst_x] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ (by simp [x])) hv

structure Panel (P : Plane K) (m : ℕ) (d w : K[X]) : Prop where
  degree : Bound (dir 1 1) P ↑(20*m:ℕ)
  left : Light.Deep 4 (20*m) (translateY d P)
  slope : Bound (inward 5 4) P (-((↑(5:ℕ):ℤ)*↑(15*m:ℕ)))
  inner : Bound (inward 7 5) P (-↑(99*m:ℕ))
  corner : entry (focus 5 4 (15*m) P) 0 (7*m) ≠ 0
  outer : Bound (inward 11 5) (translateY w (focus 5 4 (15*m) P)) (-↑(22*m:ℕ))

structure Frame (P Q : Plane K) (d w : K[X]) (J : K) : Prop where
  nz : d.eval 0 ≠ 0
  nw : w.eval 0 ≠ 0
  first : Panel P 3 d w
  second : Panel Q 5 d w
  equation : localJac 60 100 P Q = MvPolynomial.C J*x K^157
  nonzero : J ≠ 0


end J2.FourHundred.FifteenThree
