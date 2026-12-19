module

public import J2.ThreeEightyFour.TriadThird

/-! # A common scalar for the two linear corrections -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

def Root (b a d : K) := (base b).comp (X+C a) = X*(X+C d)

omit [CharZero K] [IsAlgClosed K] in
theorem Root.left (b : K) : Root b 0 (-b) := by simp [Root,base,sub_eq_add_neg]

omit [CharZero K] [IsAlgClosed K] in
theorem Root.right (b : K) : Root b b b := by
  simp [Root,base,mul_comm]

omit [CharZero K] [IsAlgClosed K] in
theorem Root.zero (h : Root b a d) : (base b).eval a = 0 := by
  have hh := congrArg (eval 0) h
  simpa [eval_comp] using hh

omit [CharZero K] [IsAlgClosed K] in
theorem Root.coefficient (h : Root b a d) (n : ℕ) (G : K[X]) :
    ((base b^n*G).comp (X+C a)).coeff n = d^n*G.eval a := by
  rw [mul_comp,pow_comp,h,mul_pow,mul_assoc]
  have ht := coeff_X_pow_mul ((X+C d)^n*G.comp (X+C a)) n 0
  simpa [coeff_zero_eq_eval_zero,eval_comp] using ht

variable {p q : Place K}

omit [IsAlgClosed K] in
theorem common (h : Rows P b c f) (hc : Corner P p) (hr : Root b p.a d)
    (hd : d ≠ 0) (hy : Bound (axis 1) P 48)
    (ht : slice P 46 = base b^115*(C u+base b*B)) :
    u/(15*c) + 3*d^5*p.z*p.e = 0 := by
  have he := hc.velocity hy
  rw [ht,h.top,mul_comm (C c),hr.coefficient,hr.coefficient,eval_add,eval_C,eval_mul,
    hr.zero,zero_mul,add_zero,eval_C] at he
  have hn := h.cn
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 115 hd)
  linear_combination he

theorem Rows.common (h : Rows P b c f) (hp : Pair P Q b)
    (ha : p.a = 0) (hb : q.a = b) (hu : Corner P p) (hv : Corner P q) :
    ∃ k : K, k + 3*(-b)^5*p.z*p.e = 0 ∧ k + 3*b^5*q.z*q.e = 0 := by
  obtain ⟨u,F,ht⟩ := h.third hp
  exact ⟨_,Triad.common h hu (ha.symm ▸ Root.left b) (neg_ne_zero.mpr hp.bn) hp.hp ht,
    Triad.common h hv (by rw [hb]; exact Root.right b) hp.bn hp.hp ht⟩

end J2.ThreeEightyFour.Triad
