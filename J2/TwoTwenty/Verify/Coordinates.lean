module

public import J2.TwoTwenty.Verify.Quadratic
public import J2.TwoTwenty.Verify.Certificate
public import J2.TwoTwenty.Verify.Family

/-! # Prime labels for common and exceptional projective coordinates -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

variable {E : Type*} [Field E] {p : Coords E} {t : E} {z k h : ℕ → E}
  {u w : ℕ → Expr} {js : List ℕ}

def assign (p : Coords E) (t : E) (z : ℕ → E) : ℕ → E
  | 2 => t
  | 3 => p.m
  | 5 => p.u
  | 7 => p.y
  | 11 => p.c
  | 13 => p.A
  | 17 => p.w
  | j => z j

theorem prime (σ : ℕ → E) {j : ℕ} (hj : Nat.Prime j) :
    Represents σ (variableAt j) (σ j) :=
  Check.value_prime σ hj ▸ Represents.atom σ j

theorem assigned (hk : ∀ i, Represents (assign p t z) (u i) (k i))
    (hh : ∀ i, 23 ≤ i → i < 31 → Represents (assign p t z) (w i) (p.l*h i)) :
    Encoding (assign p t z) p k h u w :=
  ⟨prime _ (by decide : Nat.Prime 3),prime _ (by decide : Nat.Prime 5),
    prime _ (by decide : Nat.Prime 7),prime _ (by decide : Nat.Prime 11),
    prime _ (by decide : Nat.Prime 13),prime _ (by decide : Nat.Prime 17),hk,hh⟩

variable [CharP E 31]

theorem assigned_coeff (p : Coords E) (t : E) (z : ℕ → E) (m n i : ℕ) :
    Represents (assign p t z) (coeff m n i) ((family m n t).coeff i) := by
  have hh := coeff_ok (assign p t z) m n i
  rw [Check.value_prime _ (by decide : Nat.Prime 2)] at hh
  exact hh

theorem tail_only (hp : p.active) (he : p.m*p.y = p.u^2)
    {ps : List Expr} (hr : Relations (assign p t z) 2 ps)
    {d : Word} {y : E} (hd : Encodes t d y) (hy : y ≠ 0)
    {n : ℕ} {c : Proof} (hc : clears ps n d (7::11::13::17::js) c = true) :
    p.l ≠ 0 ∧ ∀ j ∈ js, Check.value (assign p t z) j = 0 := by
  let σ := assign p t z
  have hs : Check.value σ 3 = 0 → Check.value σ 5 = 0 := by
    rw [Check.value_prime σ (by decide : Nat.Prime 3),
        Check.value_prime σ (by decide : Nat.Prime 5)]
    change p.m = 0 → p.u = 0
    intro hm
    exact eq_zero_of_pow_eq_zero (show p.u^2 = 0 by rw [← he,hm,zero_mul])
  have h₂ : Check.value σ 2 = t := Check.value_prime σ (by decide : Nat.Prime 2)
  have hx := clears_zero hr hs (h₂.symm ▸ hd) hy hc
  simp only [List.forall_mem_cons,Check.value_prime _ (by decide : Nat.Prime 3),
    Check.value_prime _ (by decide : Nat.Prime 5),Check.value_prime _ (by decide : Nat.Prime 7),
    Check.value_prime _ (by decide : Nat.Prime 11),Check.value_prime _ (by decide : Nat.Prime 13),
    Check.value_prime _ (by decide : Nat.Prime 17)] at hx
  obtain ⟨hm,hu,hy',hc',hA,hw,ht⟩ := hx
  refine ⟨?_,ht⟩
  rcases hp with hp|hp|hp|hp|hp|hp|hp
  · exact (hp hm).elim
  · exact (hp hu).elim
  · exact (hp hy').elim
  · exact (hp hc').elim
  · exact hp
  · exact (hp hA).elim
  · exact (hp hw).elim

end J2.TwoTwenty.Verify
