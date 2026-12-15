module

public import J2.SevenPairs.Frobenius
public import J2.SevenPairs.Far

/-! # Exclusion of the seven pairs of simple roots -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

theorem phase_pair (ha : a^3 = 1+z) (hb : b^3 = 1+z) : Phase z (a+b) := by
  by_cases he : a = b
  · left
    rw [← he]
    linear_combination 8*ha
  have hh : a^2+a*b+b^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    linear_combination ha-hb
  right
  linear_combination (2*a+b)*hh-ha

theorem eval_even (hf : f.natDegree ≤ 3) (u : K) :
    f.eval u + f.eval (-u) = 2*f.eval 0+2*f.coeff 2*u^2 := by
  have h : f.natDegree < 4 := by omega
  rw [eval_eq_sum_range' h,eval_eq_sum_range' h,← coeff_zero_eq_eval_zero]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

variable [CharP K 17] [IsAlgClosed K]

omit [CharP K 17] in
theorem root_phase (hd : f.natDegree ≤ 3) (hn : f.eval 0 ≠ 0)
    (he : base K ∣ C (f.eval 0^3)*(X^2+1)-f^3)
    (hz : z = 2 ∨ z^2-3*z+9 = 0) :
    Phase z (2+(2*f.coeff 2/f.eval 0)*z) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have hh (u : K) (hu : u^2 = z) : (f.eval u/f.eval 0)^3 = 1+z := by
    have hp : (base K).IsRoot u := by
      rw [IsRoot,base,eval_mul,eval_mul,eval_sub,eval_add,eval_sub,eval_mul,eval_pow,
        eval_pow,eval_pow,eval_X,eval_ofNat,eval_ofNat,eval_ofNat,hu]
      rcases hz with rfl|hz <;> simp [*]
    have hv := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hp).trans he)
    rw [IsRoot,eval_sub,eval_mul,eval_C,eval_add,eval_pow,eval_X,eval_one,eval_pow,hu] at hv
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn)]
    linear_combination -hv
  have hv := phase_pair (hh t ht) (hh (-t) ((neg_sq _).trans ht))
  rw [← add_div,eval_even hd,ht] at hv
  convert hv using 1
  field_simp

theorem Near.impossible (h : Near f g) : False := by
  obtain ⟨p,hp⟩ := h.normalize
  have h₁ := hp.df
  obtain ⟨U,v,hU,hv,hd⟩ := hp.cube
  rw [hp.unique] at h₁ hd
  have hv' : v ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,zero_sub,dvd_neg] at hd
    have hh := (base_regular (K := K)).squarefree.isRadical 3 U hd
    have := natDegree_le_of_dvd hh (hv.resolve_left (by simp [hz]))
    omega
  have he : v = U.eval 0 ^3 := by
    have hh := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr
      (show (base K).IsRoot 0 by simp [IsRoot,base])).trans hd)
    simpa [IsRoot,sub_eq_zero] using hh
  rw [he] at hv' hd
  have hn : U.eval 0 ≠ 0 := fun he' => hv' (by rw [he',zero_pow (by decide)])
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-27:K) (by decide : 0 < 2)
  have h₂ : (2:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 2) (by decide)
  have hz : ((t+3)/2)^2-3*((t+3)/2)+9 = 0 := by
    field_simp
    linear_combination ht
  exact incompatible hz (root_phase hU hn hd (.inl rfl)) (root_phase hU hn hd (.inr hz))

omit [CharP K 17] in
theorem Model.impossible [CharZero K] (h : Model f g) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 17)
  let _ := Good.closed_residue A
  obtain ⟨p,q,hp|hp⟩ := h.frames (A := A)
  · exact hp.impossible
  exact hp.impossible

omit [CharP K 17] in
theorem no_plain [CharZero K] {P Q R : Plane K} {J : K} (h : Input P Q R f J a b)
    (s : Stage P Q a g) (ho : Plain g) : False := by
  obtain ⟨_,_,hh⟩ := s.model h ho
  exact hh.impossible

end J2.SevenPairs
