module

public import J2.Coefficients.Leading

/-! # Coefficients at an upper degree bound, including a vanishing leading term -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {f g : Polynomial K} {a b : K} {m n : ℕ}

structure Peak (f : Polynomial K) (n : ℕ) (a : K) : Prop where
  degree : f.natDegree ≤ n
  coeff : f.coeff n = a

theorem peak (h : f.natDegree ≤ n) : Peak f n (f.coeff n) := ⟨h,rfl⟩

namespace Peak

theorem const (a : K) : Peak (C a) 0 a := ⟨by simp,by simp⟩

theorem var : Peak (K := K) X 1 1 := ⟨by simp,by simp⟩

theorem nat (m : ℕ) : Peak (m:Polynomial K) 0 m := by simpa using const (K := K) m

theorem mul (h : Peak f m a) (g' : Peak g n b) : Peak (f*g) (m+n) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.degree g'.degree),
    by rw [coeff_mul_add_eq_of_natDegree_le h.degree g'.degree,h.coeff,g'.coeff]⟩

theorem pow (h : Peak f m a) (n : ℕ) : Peak (f^n) (n*m) (a^n) :=
  ⟨natDegree_pow_le.trans (Nat.mul_le_mul_left _ h.degree),
    by rw [coeff_pow_of_natDegree_le h.degree,h.coeff]⟩

theorem add (h : Peak f m a) (g' : Peak g m b) : Peak (f+g) m (a+b) :=
  ⟨natDegree_add_le _ _ |>.trans (max_le h.degree g'.degree),
    by rw [coeff_add,h.coeff,g'.coeff]⟩

theorem sub (h : Peak f m a) (g' : Peak g m b) : Peak (f-g) m (a-b) :=
  ⟨natDegree_sub_le _ _ |>.trans (max_le h.degree g'.degree),
    by rw [coeff_sub,h.coeff,g'.coeff]⟩

theorem up (h : Peak f n a) (hm : n < m) : Peak f m 0 :=
  ⟨h.degree.trans hm.le,coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hm)⟩

theorem eq (h : Peak f n a) (hf : f = 0) : a = 0 := by rw [← h.coeff,hf,coeff_zero]

end Peak
end J2
