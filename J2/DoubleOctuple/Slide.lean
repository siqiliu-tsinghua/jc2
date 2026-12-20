module

public import J2.DoubleOctuple.Read
public import J2.Residue.Regular

/-! # Polynomial translations up to both successive separations -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

def slide (A : K[X]) := subst (x K) (y K + along A)

omit [CharZero K] [IsAlgClosed K] in
@[simp] theorem slide_x (A : K[X]) : slide A (x K) = x K := subst_x ..

omit [CharZero K] [IsAlgClosed K] in
@[simp] theorem slide_y (A : K[X]) : slide A (y K) = y K + along A := subst_y ..

omit [CharZero K] [IsAlgClosed K] in
@[simp] theorem slide_along (A B : K[X]) : slide A (along B) = along B := subst_along ..

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_along (m : ℕ) (A : K[X]) : zoom m 1 (along A) = along A := by
  rw [zoom,pow_one,subst_along]

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_y (m : ℕ) : zoom m 1 (y K) = x K^m*y K := subst_y ..

structure Move (P Q U V : Plane K) (z : K) (A : K[X]) : Prop where
  root : A.eval 0 = z
  first : slide A P = U
  second : slide A Q = V
  read : ∀ {G m N i v}, 0 < m → Value (center z P) (center z G) m N i v →
    Value U (slide A G) m N i v

omit [CharZero K] [IsAlgClosed K] in
theorem move {r s d : ℕ} (path : Shifts r s d k (center z P) (center z Q) U V) :
    ∃ A, Move P Q U V z A := by
  induction path with
  | refl =>
    refine ⟨C z,by simp,?_,?_,?_⟩
    · simp [slide,center]
    · simp [slide,center]
    · intro G m N i v hm hv
      simpa only [slide,along_C,center] using hv
  | @push U V H a w _ t _ _ _ ih =>
    obtain ⟨A,h⟩ := ih
    have he (R : Plane K) : slide (C w*X^a+A) R = subst (x K) (shiftY a w) (slide A R) := by
      simp [slide,subst_subst,shiftY,subst_along,add_assoc]
    refine ⟨C w*X^a+A,by simp [t.ap.ne',h.root],by rw [he,h.first],by rw [he,h.second],?_⟩
    intro G m N i v hm hv
    rw [he]
    exact (h.read hm hv).shift hm t.ap w

def trail (A B : K[X]) := A + X^3*B

omit [CharZero K] [IsAlgClosed K] in
theorem trail_root (ha : A.eval 0 = z) (B : K[X]) : (trail A B).eval 0 = z := by
  simp [trail,ha]

omit [CharZero K] [IsAlgClosed K] in
theorem trail_zoom (A B : K[X]) :
    zoom 3 1 (slide A (moveY (trail A B))) = x K^3 * moveY B := by
  have hx : zoom 3 1 (x K) = x K := by rw [zoom,subst_x,pow_one]
  simp only [hx,slide_x,trail,moveY,map_sub,slide_y,slide_along,zoom_y,zoom_along,map_add,map_mul,
    map_pow,along_X]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem trail_slide (A B : K[X]) (P : Plane K) :
    zoom 3 1 (slide (trail A B) P) = slide B (zoom 3 1 (slide A P)) := by
  simp only [zoom,slide,subst_subst,pow_one,subst_x,subst_y,map_add,map_mul,map_pow,
    subst_along,trail,along_X]
  congr 2
  ring

end J2.DoubleOctuple
