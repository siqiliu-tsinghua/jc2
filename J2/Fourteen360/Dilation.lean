module

public import J2.Fourteen360.Actual

/-! # Two homogeneous dilations of the finite equations -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

def dil (a d : K) (U : ℕ → K) (m : ℕ) := U m*a*d^m

private theorem conv_dil (U V : ℕ → K) (a c d : K) :
    conv (dil a d U) (dil c d V) = dil (a*c) d (conv U V) := by
  funext m
  simp only [conv,dil,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show d^m = d^i*d^(m-i) by rw [← pow_add,Nat.add_sub_of_le
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]]
  ring

private theorem scaled_dil (a b d : K) (F : Series K) (k : ℕ) :
    scale a b d F k = dil (a*b^k) d (F k) := by
  funext m
  simp [scale,dil,mul_assoc]

private theorem undo_dil (U : ℕ → K) (a d L : K) :
    undo (L*d) (dil a d U) = dil a d (undo L U) := by
  funext m
  induction m with
  | zero => simp [undo,dil]
  | succ m ih => rw [undo,ih,dil,dil,dil,undo,pow_succ]; ring

private theorem second_dil (F : Series K) (a b d : K) :
    second (scale a b d F) = dil (a^2*b^2) d (second F) := by
  funext m
  simp only [second,scaled_dil,conv_dil,dil]
  ring

private theorem third_dil (F : Series K) (a b d : K) :
    third (scale a b d F) = dil (a^3*b^3) d (third F) := by
  funext m
  simp only [third,scaled_dil,conv_dil,dil]
  ring

private theorem left_dil (F G : Series K) (L a b c d : K) (k m : ℕ) :
    leftSide (scale a b d F) (scale c b d G) (L*d) k m =
      leftSide F G L k m * (a*c*b^k*d^m) := by
  cases m with
  | zero => simp [leftSide,delay,scaled]
  | succ m => rw [leftSide,leftSide,delay,delay,scaled,scaled,pow_succ]; ring

private theorem right_dil (F G : Series K) (L a b c d : K) (k m : ℕ) :
    rightSide (scale a b d F) (scale c b d G) (L*d) k m =
      rightSide F G L k m * (a*c*b^k*d^m) := by
  by_cases hk : k = 11
  · subst k
    simp only [rightSide,ite_true,lead,scale,mul_pow]
    ring
  simp [rightSide,hk]

theorem Rows.scale (h : Rows F G L) (a b c d : K) :
    Rows (Fold.scale a b d F) (Fold.scale c b d G) (L*d) := by
  refine ⟨fun k m hm hn => h.first _ _ hm (by intro he; simp [Fold.scale,he] at hn),
    fun k m hm hn => h.second _ _ hm (by intro he; simp [Fold.scale,he] at hn),?_,?_,?_⟩
  · intro k m hk hm
    rw [left_dil,right_dil,h.jac k m hk hm]
  · intro m hi hm
    rw [second_dil,dil,h.quadratic m hi hm,zero_mul,zero_mul]
  intro m hi hm
  rw [third_dil,undo_dil,undo_dil,dil,h.cubic m hi hm,zero_mul,zero_mul]

end J2.Fourteen360
