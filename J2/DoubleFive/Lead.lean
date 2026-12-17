module

public import J2.DoubleFive.Angle
public import J2.DoubleFive.Reduced

/-! # The three leading relations and the coefficient of the source -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check

namespace Code

def g6 := tag 5 6 7
def b9 := tag 5 9 5
def c12 := tag 5 12 3
def d15 := tag 5 15 1

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

theorem Exact.angle (h : Exact σ) :
    Angle (value σ g6) (value σ b9) (value σ c12) (value σ d15) (value σ J) := by
  refine ⟨?_,?_,?_,?_,h.jn⟩
  · have he := h.r21_7_ok
    change eval σ [(d15*g6,5),(b9*c12,5),(b9*g6*g6,-2)] = 0 at he
    simp only [eval,value_mul] at he
    push_cast at he
    linear_combination he
  · have he := h.r24_5_ok
    change eval σ [(b9*d15,-50),(c12*c12,-25),(g6*g6*c12,20),
      (b9*b9*g6,20),(g6*g6*g6*g6,-3)] = 0 at he
    simp only [eval,value_mul] at he
    push_cast at he
    linear_combination he
  · have he := h.r27_3_ok
    change eval σ [(c12*d15,-225),(g6*g6*d15,-25),(b9*c12*g6,65),
      (b9*b9*b9,30),(b9*g6*g6*g6,-8)] = 0 at he
    simp only [eval,value_mul] at he
    push_cast at he
    linear_combination he
  · have he := h.tri19_ok valJ (List.mem_cons_self ..)
    change eval σ (form (J,125,[(d15*d15,750),(b9*g6*d15,150),
      (g6*c12*c12,-180),(b9*b9*c12,-90),(g6*g6*g6*c12,24)])) = 0 at he
    rw [eval_form] at he
    simp only [eval,value_mul] at he
    push_cast at he
    linear_combination -he

variable {p q : ℕ × ℕ → K} {a b d j : K}

theorem lead (h : Realized (K := K) p q a b d j) :
    Angle (p (6,7)) (p (9,5)) (p (12,3)) (p (15,1)) j := by
  have he := (exact_of h).angle
  simp (disch := decide) only [g6,b9,c12,d15,J,read_tag,read_label] at he
  exact he

end Code

end J2.DoubleFive
