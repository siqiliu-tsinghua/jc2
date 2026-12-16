module

public import J2.NineTwelve.Angle
public import J2.DoubleRim.Zoom
public import J2.Sixfold.Shift
public import J2.Residue.ReadZoom

/-! # Combining the two successive changes of coordinates -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

open DoubleRim

omit [CharZero K] in
theorem expand_focus (h : Bound (inward i j) P (-((i:ℤ)*m))) :
    zoom i j P = x K^(i*m)*focus i j m P := by
  rw [focus,← Nat.cast_mul] at *
  exact zoom_eq h

omit [CharZero K] in
theorem nine_window (u : K)
    (h : Bound (inward 1 1) (center 0 P) ((-((1:ℕ):ℤ)*m)))
    (h' : Bound (inward 1 3) (center u (focus 1 1 m (center 0 P))) ((-((1:ℕ):ℤ)*n))) :
    window 1 0 u P =
      x K^(3*m+n)*focus 1 3 n (center u (focus 1 1 m (center 0 P))) := by
  have he : window 1 0 u P = zoom 1 3 (center u (zoom 1 1 (center 0 P))) := by
    simp [window,zoom,tilt,shiftY,center,subst_subst]
    congr 2
    ring
  rw [he,expand_focus h,map_mul,map_mul,expand_focus h']
  simp only [center,zoom,map_pow,subst_x,← pow_mul,one_mul,pow_add,mul_assoc]

def bend (v : K) := subst (x K) (shiftY 2 v)

omit [CharZero K] in
theorem twelve_window (b v : K)
    (h : Bound (inward 5 7) (center b P) ((-((5:ℕ):ℤ)*m)))
    (h' : Bound (inward 13 3) (bend v (center 0 (focus 5 7 m (center b P)))) ((-((13:ℕ):ℤ)*n))) :
    window 7 b v P =
      x K^(3*(5*m)+13*n)*focus 13 3 n (bend v (center 0 (focus 5 7 m (center b P)))) := by
  have he : window 7 b v P = zoom 13 3 (bend v (center 0 (zoom 5 7 (center b P)))) := by
    simp [window,zoom,tilt,bend,shiftY,center,subst_subst,← pow_mul]
    congr 2
    ring
  rw [he,expand_focus h,map_mul,map_mul,map_mul,expand_focus h']
  simp only [center,bend,zoom,map_pow,subst_x,← pow_mul,pow_add,mul_assoc]

/-- The only preceding integral slope in the sevenfold grid is two. -/
theorem one_shift {t : ℤ} (h : Chart P Q 2 3 24 16 5) (hp : Grid P 5 7 t)
    (path : Shifts 2 3 16 5 P Q U V) (tie : Tie U V 2 3 5 13 3) :
    ∃ v : K, U = bend v P ∧ V = bend v Q := by
  cases path with
  | refl => exact ⟨0,by simp [bend,shiftY],by simp [bend,shiftY]⟩
  | @push A B H i v path w _ l hz =>
    have hi := l.after w hz tie
    have hh : Starts A (2*5) := by
      constructor <;> rw [path.border_eq.1]
      · exact h.first.ne
      exact h.first.ord
    have hd := (path.grid h hp).pure l hz h.rp h.kp hh.mem
    have ha := w.ap
    obtain rfl : i = 2 := by omega
    refine ⟨v,?_⟩
    cases path with
    | refl => exact ⟨rfl,rfl⟩
    | @push _ _ _ j _ path' w' _ l' hz' =>
      have hj := l'.after w' hz' w
      have hj' := w'.ap
      obtain rfl : j = 1 := by omega
      obtain ⟨rfl,rfl⟩ := Sixfold.same path' w' le_rfl
      exact absurd (hp.pure l' hz' h.rp h.kp h.first.mem) (by decide)

end J2.NineTwelve
