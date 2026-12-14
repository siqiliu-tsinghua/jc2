module

public import J2.IntegralAxis.Flow

/-! # Transport of the cubic correction along an affine infinitesimal action -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

theorem Rows.shear (hr : Rows A B F (G+C a*A) H I M N j h U V) :
    Rows A B F G H (I-C a*F) M (N-C a*H) j h U V := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hr
  refine ⟨h₀,?_,?_,?_⟩
  · simp only [variation,br,map_add,derivative_C_mul] at h₁ ⊢
    norm_num at h₁ ⊢
    linear_combination h₁
  · simp only [variation,br,map_add,map_sub,derivative_C_mul] at h₂ ⊢
    norm_num at h₂ ⊢
    linear_combination h₂
  simp only [variation,br,map_add,map_sub,derivative_C_mul] at h₃ ⊢
  norm_num at h₃ ⊢
  linear_combination h₃

theorem push_br (i l k : ℕ) (s u : K) (A B : Polynomial K) :
    push k (i+l+1) s u (br (i+1) (l+1) A B) =
    br i (l+1) (flow k (i+1) s u A) B + br (i+1) l A (flow k (l+1) s u B) := by
  simp only [br,push,flow,map_sub,map_add,derivative_mul,derivative_C,derivative_X,
    derivative_natCast,Nat.cast_add,Nat.cast_one,map_mul,map_one,map_natCast,derivative_one]
  ring

theorem push_add (k i : ℕ) (s u : K) (A B : Polynomial K) :
    push k i s u (A+B) = push k i s u A + push k i s u B := by
  simp only [push,flow,map_add]
  ring

def triple (k i : ℕ) (s u : K) (F H M : Polynomial K) :=
  3*M-3*flow k i s u H+flow k i s u (flow k (i+1) s u F)

def force (k : ℕ) (s u h : K) (U V : Polynomial K) :=
  3*V-3*push k 4 s u U+push k 4 s u (push k 5 s u (C h))

theorem Rows.transport (hr : Rows A B (flow k 3 s u A) (flow k 4 s u B) H I M N j h U V) :
    variation 3 A B (triple k 1 s u (flow k 3 s u A) H M)
      (triple k 2 s u (flow k 4 s u B) I N) = force k s u h U V := by
  let F := flow k 3 s u A
  let G := flow k 4 s u B
  have h₁ : push k 5 s u (C h) =
      br 1 4 (flow k 2 s u F) B + br 2 3 F G +
      (br 2 3 F G + br 3 2 A (flow k 3 s u G)) := by
    rw [← hr.first,variation,push_add]
    exact congrArg₂ (·+·) (push_br 1 3 k s u F B) (push_br 2 2 k s u A G)
  have h₂ : push k 4 s u U =
      br 0 4 (flow k 1 s u H) B + br 1 3 H G +
      (br 2 2 F I + br 3 1 A (flow k 2 s u I)) + push k 4 s u (br 2 3 F G) := by
    rw [← hr.second,variation,push_add,push_add]
    exact congrArg (· + push k 4 s u (br 2 3 F G))
      (congrArg₂ (·+·) (push_br 0 3 k s u H B) (push_br 2 1 k s u A I))
  have h₃ : push k 4 s u (push k 5 s u (C h)) =
      variation 3 A B (flow k 1 s u (flow k 2 s u F)) (flow k 2 s u (flow k 3 s u G))+
      3*push k 4 s u (br 2 3 F G) := by
    rw [h₁,push_add,push_add,push_add,variation,push_br 0 3,push_br 2 1,push_br 1 2]
    change br 0 4 _ _ + br 1 3 _ G + _ + (_ + (br 2 2 F _ + _)) = _
    ring
  rw [force,h₃,h₂,← hr.third]
  change variation 3 A B (triple k 1 s u F H M) (triple k 2 s u G I N) =
    3*(variation 3 A B M N + br 2 2 F I + br 1 3 H G) - _ + _
  simp only [variation,triple,br,map_add,map_sub,derivative_mul,derivative_ofNat]
  norm_num
  ring

theorem force_affine (k : ℕ) (s u h v w a b : K) :
    ∃ t : K, force k s u h (C w*X+C a) (C v*X+C b) =
      C (3*(v-(2-4*k)*s*w))*X+C t := by
  let d := (1-5*k)*s*h
  have he : push k 5 s u (C h) = C d := by
    simp only [d,push,flow,derivative_C,map_mul,map_sub,map_natCast,Nat.cast_ofNat,map_ofNat,map_one]
    ring
  refine ⟨3*b-3*(u*w+(1-4*k)*s*a)+(1-4*k)*s*d,?_⟩
  rw [force,he]
  simp only [push,flow,map_add,map_sub,map_mul,map_natCast,map_one,map_ofNat,Nat.cast_ofNat,
    derivative_C,derivative_X,derivative_mul]
  ring

theorem triple_low {i n : ℕ} (s u : K)
    (hf : F.natDegree < n) (hh : H.natDegree < n) (hm : M.natDegree < n) :
    (triple k i s u F H M).natDegree < n := by
  have hl (A : Polynomial K) : (3*A).natDegree ≤ A.natDegree := by
    rw [← map_ofNat C]
    exact natDegree_C_mul_le ..
  exact (natDegree_add_le ..).trans_lt (max_lt ((natDegree_sub_le ..).trans_lt
    (max_lt ((hl _).trans_lt hm) ((hl _).trans_lt ((flow_le ..).trans_lt hh))))
    ((flow_le ..).trans_lt ((flow_le ..).trans_lt hf)))

end J2.IntegralAxis
