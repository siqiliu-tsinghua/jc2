module

public import J2.Sixfold392.Product

/-! # Contributions to a prescribed cell -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

structure Shot where
  sq : Bool
  r : Node
  u : Node
  deriving DecidableEq, Repr

def shots (o : Bool) (L M : List Node) : List Shot :=
  L.flatMap fun r => M.map fun u => ⟨o,r,u⟩

def Shot.pay (a b c d t : K) (f₁ g₁ : Cell → K) (s : Cell) (q : Shot) :=
  ((if q.sq then 7 else 2)*q.r.co f₁ d*q.u.co (if q.sq then f₁ else g₁) d) *
    (shot q.sq q.r q.u).read a b c d t s

def count (a b c d t : K) (f₁ g₁ : Cell → K) (s : Cell) (L : List Shot) :=
  (L.map (Shot.pay a b c d t f₁ g₁ s)).sum

def allShots := shots false (start::tail6) tail7 ++ shots true tail6 tail6

variable {F : Plane K →ₗ[K] K} {s : Cell} {f₁ g₁ : Cell → K}

theorem quad_ne : quad a b c d t ≠ 0 := by
  intro he
  have hh := quad_border (a := a) (b := b) (c := c) (d := d) (t := t)
  rw [he,map_zero] at hh
  exact (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)) hh.symm

theorem Tap.line (h : Tap (quad a b c d t) s F) (o : Bool) (r : Node) (M : List Node) :
    F (op o (quad a b c d t) (Sixfold392.line f₁ d (quad a b c d t) r)
      (expand (if o then f₁ else g₁) d (quad a b c d t) M)) =
    count a b c d t f₁ g₁ s (M.map fun u => ⟨o,r,u⟩) := by
  induction M with
  | nil => cases o <;> simp [expand,op,count,localJac,radial]
  | cons u M ih =>
    simp only [expand,count,List.map_cons,List.sum_cons] at ih ⊢
    rw [op_right,map_add,ih,op_line _ _ _ _ _ quad_ne,scaleF,h.read (shot_ok ..)]
    rfl

theorem Tap.total (h : Tap (quad a b c d t) s F) (o : Bool) (L M : List Node) :
    F (op o (quad a b c d t) (expand f₁ d (quad a b c d t) L)
      (expand (if o then f₁ else g₁) d (quad a b c d t) M)) =
    count a b c d t f₁ g₁ s (shots o L M) := by
  induction L with
  | nil => cases o <;> simp [expand,op,count,shots,localJac,radial]
  | cons r L ih =>
    simp only [shots,count,List.flatMap_cons,List.map_append,List.sum_append] at ih ⊢
    rw [show ∀ f d V, expand f d V (r::L) = Sixfold392.line f d V r+expand f d V L by
      intros; simp [expand],op_left,map_add,ih,h.line]
    rfl

theorem Tap.coupled (h : Tap (quad a b c d t) s F)
    (hp : P = build (quad a b c d t) d f₁ (cells 6))
    (hq : Q = build (quad a b c d t) d g₁ (cells 7)) :
    F (2*Sixfold392.coupled (quad a b c d t) P Q) = count a b c d t f₁ g₁ s allShots := by
  rw [← op_system,map_add,hp,hq]
  have h₁ := h.total (f₁ := f₁) (g₁ := g₁) false (start::tail6) tail7
  have h₂ := h.total (f₁ := f₁) (g₁ := g₁) true tail6 tail6
  rw [first6,right7] at h₁
  rw [left6,left6] at h₂
  simp only [Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [h₁,h₂]
  simp only [allShots,count,List.map_append,List.sum_append]


end J2.Sixfold392
