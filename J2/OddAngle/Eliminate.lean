module

public import J2.OddAngle.Frame

/-! # A low-degree multiple obtained from two polynomial divisions -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {m n k : ℕ}
    {A B S L R T U D Z s v r h b c : K[X]} {a u J t : K}

def factor (h : K[X]) := X^2*h+1
def line (a : K) := 4*(C a*X^2)+1

def middle (a : K) (s v h : K[X]) := 3*(line a*s)+4*(factor h*v)
def short (a : K) (v h : K[X]) := 9*(line a*X^2*v)+4*(factor h)^2-9*line a

omit [CharZero K] in
theorem line_cap (a : K) : Cap (line a) 2 := by
  have ht : Cap (C a) 0 := by simp [Cap]
  exact (((ht.mul ((show Cap (X:K[X]) 1 from natDegree_X.le).pow 2)).scale 4).add
    (show Cap (1:K[X]) 0 by simp [Cap]))

namespace Frame

variable (g : Frame m s v h Z a)
include g

omit [CharZero K] in
theorem div_eq : s*factor h = 3*(X^2*v^2)+(C a-3*v-h) := by
  unfold factor
  linear_combination g.relation

theorem full : (factor h).natDegree = m-7 := by
  have hm := g.size
  have hs := g.degree
  have hv := g.sizes.2
  have hn : s ≠ 0 := by intro e; simp [e] at hs; omega
  have hn' : v ≠ 0 := by intro e; simp [e] at hv; omega
  have hh : factor h ≠ 0 := by
    intro he
    have := congrArg (fun p : K[X] => p.eval 0) he
    simp [factor] at this
  have ht : (3*(X^2*v^2)).natDegree = 2+2*(m-5) := by
    rw [← map_ofNat (C : K →+* K[X]) 3,natDegree_C_mul (by norm_num),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn'),natDegree_X_pow,natDegree_pow,hv]
  have hl : Cap (C a-3*v-h) (m-5) :=
    (((show Cap (C a) 0 by simp [Cap]).sub (g.low.scale 3)).sub g.small).trans (by omega)
  have hd := congrArg natDegree g.div_eq
  rw [natDegree_mul hn hh,hs,natDegree_add_eq_left_of_natDegree_lt
    (lt_of_le_of_lt hl (by omega)),ht] at hd
  omega

omit [CharZero K] in
theorem four : Cap (middle a s v h) 4 := by
  have hm := g.size
  have hm' := g.upper
  have h₁ : Cap (C a-3*v-h) (m-5) :=
    (((show Cap (C a) 0 by simp [Cap]).sub (g.low.scale 3)).sub g.small).trans (by omega)
  have h₂ : Cap (s*middle a s v h) (m+3) := by
    rw [show s*middle a s v h =
      3*(s^2*(4*(C a*X^2)+1)+4*(X^2*v^3))+4*(v*(C a-3*v-h)) by
        unfold middle line
        linear_combination 4*v*g.div_eq]
    exact ((g.gap.scale 3).add ((g.low.mul h₁).scale 4)).trans (by omega)
  exact (h₂.factor g.degree (by omega)).trans (by omega)

omit [CharZero K] in
theorem short_eq :
    v*short a v h = middle a s v h*factor h+3*(line a*(h-C a)) := by
  unfold short middle
  linear_combination -3*line a*g.div_eq

theorem two : Cap (short a v h) 2 := by
  have hm := g.size
  have h₁ : Cap (h-C a) (m-9) :=
    (g.small.sub (show Cap (C a) 0 by simp [Cap])).trans (by omega)
  have h₂ : Cap (v*short a v h) (m-3) := by
    rw [g.short_eq]
    exact ((g.four.mul g.full.le).add (((line_cap a).mul h₁).scale 3)).trans (by omega)
  exact (h₂.factor g.sizes.2 (by omega)).trans (by omega)

omit [CharZero K] in
theorem multiple :
    factor h ∣ (short a v h)^2+9*(line a*short a v h)+27*((line a)^2*(1+C a*X^2)) := by
  refine ⟨4*(short a v h*factor h)+9*(line a*X^2*middle a s v h)+27*(line a)^2,?_⟩
  have he := g.short_eq
  unfold short factor at he ⊢
  linear_combination 9*line a*X^2*he

end Frame

end J2.OddAngle
