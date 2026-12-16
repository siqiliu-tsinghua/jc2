module

public import J2.FourClusters.Tangent

/-! # The first five rows and the quadratic term at order eight -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}


/-- Below the sixth level the only potentially active row is the fourth. -/
def Quiet (P : Plane K) (n : ℕ) : Prop :=
  ∀ j, 0 < j → j < n → j ≠ 4 → coeffX P j = 0

theorem Quiet.project (hp : Quiet P i) (hq : Quiet Q i) (hi : 0 < i) (he : i ≤ 5) :
    coeffX (P*Q) i = border P*coeffX Q i+coeffX P i*border Q := by
  cases i with
  | zero => omega
  | succ i =>
    rw [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_succ',coeffX_zero,Nat.sub_zero,
      Nat.sub_self,coeffX_zero,Finset.sum_eq_zero,zero_add]
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases h : k+1 = 4
    · rw [hq _ (by omega) (by omega) (by omega),mul_zero]
    rw [hp _ (by omega) (by omega) h,zero_mul]

theorem Quiet.mul (hp : Quiet P n) (hq : Quiet Q n) (hn : n ≤ 6) : Quiet (P*Q) n := by
  intro i hi he h
  have a : Quiet P i := fun j hj ht => hp j hj (by omega)
  have b : Quiet Q i := fun j hj ht => hq j hj (by omega)
  rw [a.project b hi (by omega),hp i hi he h,hq i hi he h,zero_mul,mul_zero,add_zero]

theorem Quiet.linear (hp : Quiet P i) (hq : Quiet Q i) (hi : 0 < i) (he : i ≤ 5) :
    coeffX (Q^3-P^4) i =
      3*(border Q)^2*coeffX Q i-4*(border P)^3*coeffX P i := by
  have hpp := hp.mul hp (by omega)
  have hqq := hq.mul hq (by omega)
  rw [pow_succ Q 2,show P^4 = (P*P)*(P*P) by ring,pow_two Q,coeffX_sub,
    hqq.project hq hi he,hpp.project hpp hi he,hp.project hp hi he,hq.project hq hi he,
    map_mul,map_mul]
  ring

theorem Quiet.eight (hp : Quiet P 6) (hq : Quiet Q 6) :
    coeffX (P*Q) 8 = border P*coeffX Q 8+coeffX P 4*coeffX Q 4+coeffX P 8*border Q := by
  norm_num [coeffX_mul,Finset.sum_range_succ,hp 1 (by decide) (by decide) (by decide),
    hp 2 (by decide) (by decide) (by decide),hp 3 (by decide) (by decide) (by decide),
    hq 1 (by decide) (by decide) (by decide),hq 2 (by decide) (by decide) (by decide),
    hq 3 (by decide) (by decide) (by decide)]

theorem Quiet.quadratic (hp : Quiet P 6) (hq : Quiet Q 6) :
    coeffX (Q^3-P^4) 8 = 3*(border Q)^2*coeffX Q 8-4*(border P)^3*coeffX P 8+
      3*border Q*(coeffX Q 4)^2-6*(border P)^2*(coeffX P 4)^2 := by
  have hpp := hp.mul hp (by decide)
  have hqq := hq.mul hq (by decide)
  have hp' : Quiet P 4 := fun j hj ht => hp j hj (by omega)
  have hq' : Quiet Q 4 := fun j hj ht => hq j hj (by omega)
  rw [pow_succ Q 2,show P^4 = (P*P)*(P*P) by ring,pow_two Q,coeffX_sub,
    hqq.eight hq,hpp.eight hpp,hp.eight hp,hq.eight hq,hp'.project hp' (by decide) (by decide),
    hq'.project hq' (by decide) (by decide),map_mul,map_mul]
  ring

namespace Corner
variable (h : Corner A B u J)
include h

theorem low (hi : i < 6) : (coeffX (B^3-A^4) i).natDegree ≤ 16 := by
  obtain ⟨r,R,S,hr,he⟩ := h.residual
  rw [he,coeffX_add,coeffX_add,coeffX_vanish (dvd_mul_right _ _) hi,
    coeffX_vanish (dvd_mul_right _ _) (by omega : i < 9),add_zero,add_zero]
  exact hr.degree (by omega)

theorem low₀ : ((border B)^3-(border A)^4).natDegree ≤ 16 := by
  simpa only [coeffX_zero,map_sub,map_pow] using h.low (by decide : 0 < 6)

theorem low₈ (ha : Quiet A 6) (hb : Quiet B 6) : (coeffX (B^3-A^4) 8).natDegree ≤ 16 := by
  obtain ⟨r,R,S,hr,he⟩ := h.residual
  have hh := (show Quiet (A^2*B) 6 from by rw [sq]; exact (ha.mul ha le_rfl).mul hb le_rfl)
    2 (by decide) (by decide) (by decide)
  have hs : coeffX (x K^6*(MvPolynomial.C r*(A^2*B))) 8 = 0 := by
    rw [show 8 = 6+2 by decide,coeffX_pad]
    ext j
    rw [coeffX_coeff,entry_scale,← coeffX_coeff,hh,coeff_zero,mul_zero]
  rw [he,coeffX_add,coeffX_add,hs,coeffX_vanish (dvd_mul_right _ _) (by decide : 8 < 9),
    add_zero,add_zero]
  exact hr.degree (by decide)

theorem tangent_at [CharZero K] (hi : 0 < i) (hi' : i ≤ 5)
    (ha : Quiet A i) (hb : Quiet B i) :
    ∃ a b : K, coeffX A i = act (3*a) b (border A) ∧
      coeffX B i = act (4*a) b (border B) := by
  have h₈ : (coeffX A i).coeff 8 = 0 := by
    rw [coeffX_coeff]
    by_cases h₁ : i = 1
    · rw [h₁,h.one]
    by_cases h₅ : i = 5
    · rw [h₅,h.five]
    by_contra hn
    have := h.first i 8 hn
    omega
  exact tangent h.form h.un h.jn h.low₀ (h.first.degree (by omega)) h₈
    (by rw [← ha.linear hb hi hi']; exact h.low (by omega))

theorem quiet [CharZero K] : Quiet A 6 ∧ Quiet B 6 := by
  suffices ∀ n, n ≤ 6 → Quiet A n ∧ Quiet B n from this 6 le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨fun j _ h => by omega,fun j _ h => by omega⟩
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have zero (hi : 0 < i) (h₄ : i ≠ 4) : coeffX A i = 0 ∧ coeffX B i = 0 := by
      obtain ⟨a,b,hp,hq⟩ := h.tangent_at hi (by omega) ha hb
      have he : (coeffX A i).coeff 9 = 0 := by
        rw [coeffX_coeff]
        by_contra ht
        have := h.first i 9 ht
        omega
      have hf : (coeffX B i).coeff 0 = 0 := by
        rw [coeffX_coeff]
        by_contra ht
        have := h.second i 0 ht
        omega
      have hg : (border B).coeff 0 ≠ 0 := by
        intro he'
        have hz := congrArg (fun F : K[X] => F.eval 0) h.form.eqn
        have he₀ : (border A).coeff 0 = 0 := h.form.first 0 (by decide) (by decide)
        simp only [eval_sub,eval_mul,← coeff_zero_eq_eval_zero (border A),
          ← coeff_zero_eq_eval_zero (border B),he₀,he',zero_mul,mul_zero,sub_zero,eval_C] at hz
        exact mul_ne_zero (by norm_num : (4:K) ≠ 0) h.jn hz.symm
      have hu : (border A).coeff 9 = u^3 := h.form.leadA
      rw [hp,act_coeff,hu] at he
      rw [hq,act_coeff] at hf
      have h₁ := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ h.un)
      have h₂ := (mul_eq_zero.mp hf).resolve_right hg
      norm_num only [Nat.cast_ofNat,Nat.cast_zero,mul_zero,add_zero] at h₁ h₂
      have ah : a = 0 := by linear_combination h₂/4
      have bh : b = 0 := by linear_combination h₁/9-h₂/12
      simp [hp,hq,act,ah,bh]
    constructor
    · intro j hj he h₄
      rcases (Nat.le_of_lt_succ he).eq_or_lt with rfl|h
      · exact (zero hj h₄).1
      exact ha j hj h h₄
    intro j hj he h₄
    rcases (Nat.le_of_lt_succ he).eq_or_lt with rfl|h
    · exact (zero hj h₄).2
    exact hb j hj h h₄

end Corner

end J2.FourClusters
