module

public import J2.ThreeNinetyOne.Eleven.ThirteenFoldFrame
public import J2.ThreeNinetyOne.Eleven.ThirteenSevenPoint

/-! # Support and truncation for two small inverse multipliers -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Narrow Check.Box
namespace Dual

variable {ξ : Point K} {P Q : Polynomial ℕ} {l m : ℕ}

/-- The last two coordinates are inverse multipliers. Outside a final
response factor, they occur together with at least one transverse variable
or the square of the first variable. -/
def allowed (n : ℕ) (m : Mon) : Prop :=
  m.2.2.2.2.2.1 + m.2.2.2.2.2.2 ≤ n ∨
    2 ≤ m.1 + 2*(m.2.1+m.2.2.1+m.2.2.2.1+m.2.2.2.2.1)

instance (n) (m : Mon) : Decidable (allowed n m) := by unfold allowed; infer_instance

theorem allowed.zero (n : ℕ) : allowed n 0 := .inl (Nat.zero_le _)

theorem allowed.add {p q : Mon} (hp : allowed n p) (hq : allowed k q) :
    allowed (n+k) (p+q) := by
  simp only [allowed,Prod.fst_add,Prod.snd_add] at *
  omega

def level (m : Mon) : ℕ :=
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2.1 + m.2.2.2.2.2.1 + m.2.2.2.2.2.2

def fine (m : Mon) : ℕ :=
  m.1 + m.2.1 + 2*m.2.2.1 + 3*m.2.2.2.1 + 2*m.2.2.2.2.1 +
    4*m.2.2.2.2.2.1 + 4*m.2.2.2.2.2.2

def useMon (m : Mon) : Prop := level m ≤ 3 ∨ fine m ≤ 6

instance (m : Mon) : Decidable (useMon m) := by unfold useMon; infer_instance

theorem fit {m : Mon} (hm : useMon m) : m ∈ slots := by
  rw [member]
  unfold useMon level fine at hm
  unfold Seven.weight
  omega

def active : List Mon := slots.filter fun m => decide (useMon m)

theorem active_iff (m : Mon) : m ∈ active ↔ useMon m := by
  simp only [active,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨fit h,h⟩⟩

inductive Expr (ξ : Point K) (n : ℕ) : Polynomial ℕ → K → Prop
  | atom (m : Mon) (a : ℕ) (hm : allowed n m) :
      Expr ξ n (monomial (index m) a) (a*ξ.value m)
  | plus {f g : Polynomial ℕ} {u v : K} :
      Expr ξ n f u → Expr ξ n g v → Expr ξ n (f+g) (u+v)

theorem Expr.weaken (h : Expr ξ n P a) (hl : n ≤ k) : Expr ξ k P a := by
  induction h with
  | atom m i hm => exact .atom m i (by unfold allowed at *; omega)
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂

theorem Expr.left (h : Expr ξ n Q b) (m : Mon) (i : ℕ) (hm : allowed k m) :
    Expr ξ (k+n) (monomial (index m) i * Q) (i*ξ.value m*b) := by
  induction h with
  | atom r j hr =>
    have he : index m + index r = index (m+r) := by
      simp only [index,Prod.fst_add,Prod.snd_add]
      ring
    have hv : ξ.value m*ξ.value r = ξ.value (m+r) := by
      simp only [Point.value,Prod.fst_add,Prod.snd_add,pow_add]
      ring
    rw [monomial_mul_monomial,he,mul_mul_mul_comm,hv,← Nat.cast_mul]
    exact .atom _ _ (hm.add hr)
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem Expr.mul (h : Expr ξ n P a) (hg : Expr ξ k Q b) : Expr ξ (n+k) (P*Q) (a*b) := by
  induction h with
  | atom m i hm => exact hg.left m i hm
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

def total (ξ : Point K) (P : Polynomial ℕ) :=
  ∑ m ∈ active.toFinset, (P.coeff (index m) : K)*ξ.value m

theorem Expr.truncate (h : Expr ξ n P a)
    (hw : ∀ m, allowed n m → ¬useMon m → Red O (d*ξ.value m) 0) :
    Red O (d*(a-total ξ P)) 0 := by
  have ht {m : Mon} (h : m ∈ active.toFinset) := fit ((active_iff m).mp (List.mem_toFinset.mp h))
  induction h with
  | atom m i hd =>
    by_cases hm : m ∈ active
    · rw [total,Finset.sum_eq_single_of_mem _ (List.mem_toFinset.mpr hm),
        coeff_monomial_same,sub_self,mul_zero]
      · exact Red.zero O
      intro l hl hne
      rw [coeff_monomial,ite_eq_right (fun h => hne (separate (ht hl) h.symm)),
        Nat.cast_zero,zero_mul]
    rw [total,Finset.sum_eq_zero,sub_zero,mul_left_comm]
    · simpa only [mul_zero] using (Red.nat O i).mul (hw m hd (mt (active_iff m).mpr hm))
    intro l hl
    have he : index m ≠ index l := fun he =>
      hm (separate (ht hl) he.symm ▸ List.mem_toFinset.mp hl)
    rw [coeff_monomial,ite_eq_right he,Nat.cast_zero,zero_mul]
  | plus _ _ h₁ h₂ =>
    simp only [total,coeff_add,Nat.cast_add,add_mul,Finset.sum_add_distrib] at *
    convert h₁.add h₂ using 1 <;> ring

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
