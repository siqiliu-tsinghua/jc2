module

public import J2.GD.Jet.Orbit

/-! # When does a truncated fractional power of a linear factor vanish at its root? -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n k u : ℕ} {f g : Polynomial K} {z : K}

theorem eq_of_low_congr (hd : f.natDegree ≤ k) (he : g.natDegree ≤ k)
    (hh : X^(k+1) ∣ f-g) : f = g := by
  by_contra h
  have ht := natDegree_le_of_dvd hh (sub_ne_zero.mpr h)
  rw [natDegree_X_pow] at ht
  exact (Nat.not_succ_le_self k) (ht.trans (natDegree_sub_le _ _ |>.trans (max_le hd he)))

theorem Jet.power (h : Jet m n k (f^u) g) (hf : f.eval 0 = 1) : Jet (m*u) n k f g :=
  ⟨h.den,hf,h.value,by rw [Nat.mul_comm m,pow_mul]; exact h.agree⟩

theorem exact_power (hn : 0 < n) (hf : f.eval 0 = 1) (u k : ℕ) :
    Jet (n*u) n k f (f^u) :=
  ⟨hn,hf,by rw [eval_pow,hf,one_pow],by rw [Nat.mul_comm n,pow_mul,sub_self]; exact dvd_zero _⟩

variable [CharZero K]

theorem Jet.linear (h : Jet m n (k+1) f g) (hd : f.natDegree = 1)
    (hz : f.IsRoot z) (hg : g.natDegree ≤ k) (hm : 0 < m) (hl : m < n*(k+1)) :
    g.IsRoot z ↔ n ∣ m := by
  have hf₀ : f ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; omega
  have hg₀ : g ≠ 0 := by
    have hh := h.value; intro he; rw [he,eval_zero] at hh; exact zero_ne_one hh
  constructor
  · intro he
    by_contra hn
    have hh : m*f.natDegree ≠ n*g.natDegree := by
      rw [hd,mul_one]; exact fun he => hn ⟨_,he⟩
    obtain ⟨hne,h₁⟩ := theta_degree hf₀ hg₀ hh
    obtain ⟨T,hT⟩ := h.theta_eq
    rw [hT] at hne h₁
    have ht := right_ne_zero_of_mul hne
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ht,natDegree_X_pow,hd] at h₁
    have hz' : z ≠ 0 := fun he => by rw [he,IsRoot,h.base] at hz; exact one_ne_zero hz
    have hr : (theta m n f g).eval z = 0 := by
      rw [GD.theta_eq]
      simp [show g.eval z = 0 from he,show f.eval z = 0 from hz]
    rw [hT,eval_mul,eval_pow,eval_X] at hr
    have hw := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hz')
    have ht' := (rootMultiplicity_pos ht).mpr (show T.IsRoot z from hw)
    have := order_le_degree T z
    omega
  · rintro ⟨u,rfl⟩
    have hn := h.den
    have hu := Nat.lt_of_mul_lt_mul_left hl
    have hv : u ≠ 0 := by intro he; rw [he,mul_zero] at hm; omega
    have hh := exact_power hn h.base u (k+1)
    rw [eq_of_low_congr hg (by rw [natDegree_pow,hd,mul_one]; omega)
      ((hh.compare h.value).mp h),IsRoot,eval_pow,show f.eval z = 0 from hz,zero_pow hv]

end J2.GD
