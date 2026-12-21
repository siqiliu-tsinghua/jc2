module

public import J2.Pair400.Cut

/-! # 用模 31 的根重数读回两个高重因子 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

local notation "L" => Good.linear

theorem order_L (ht : t ≠ 0) (a : K) : (L a).rootMultiplicity (-t⁻¹) =
    if a = t then 1 else 0 := by
  split
  next h =>
    subst a
    apply simple_order
    · simp [Good.linear,ht]
    simp [Good.linear,ht]
  next h =>
    apply rootMultiplicity_eq_zero
    simp only [IsRoot,Good.linear,eval_add,eval_one,eval_mul,eval_C,eval_X,mul_neg,
      ← sub_eq_add_neg,sub_eq_zero]
    intro he
    apply h
    rw [← div_eq_mul_inv] at he
    simpa using (div_eq_iff ht).mp he.symm

theorem order_le_degree (hf : f ≠ 0) (t : K) : f.rootMultiplicity t ≤ f.natDegree := by
  have hh := natDegree_le_of_dvd (pow_rootMultiplicity_dvd f t) hf
  rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at hh

def mass (m n : ℕ) (a b t : K) :=
  (if a = t then m-1 else 0) + (if b = t then n-1 else 0)

theorem Mark.levels (h : Mark K m n a b) (t : K) :
    mass m n a b t = 0 ∨ mass m n a b t = 10 ∨ mass m n a b t = 23 := by
  unfold mass
  cases h <;> split_ifs <;> first | decide | omega | grind

theorem order_bin (hf : f ≠ 0) (ht : t ≠ 0) :
    (bin (m-1) (n-1) a b*f).rootMultiplicity (-t⁻¹) =
      mass m n a b t + f.rootMultiplicity (-t⁻¹) := by
  rw [rootMultiplicity_mul (mul_ne_zero (bin_ne _ _ _ _) hf),bin,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Good.linear_ne _))
      (pow_ne_zero _ (Good.linear_ne _))),
    order_pow (Good.linear_ne _),order_pow (Good.linear_ne _),order_L ht,order_L ht,mass]
  split_ifs <;> simp

theorem Mark.different [CharP K 31] (h : Mark K m n a b) (hf : f ≠ 0) (df : f.natDegree ≤ 3)
    (hg : g ≠ 0) (dg : g.natDegree ≤ 3) :
    ¬ GD.Agree 10 (bin (m-1) (n-1) a b*f) g := by
  intro he
  have ho := (h.cut hf df).orders (.small hg dg) he (-a⁻¹)
  rw [order_bin hf h.ne] at ho
  have h₁ := (order_le_degree hf (-a⁻¹)).trans df
  have h₂ := (order_le_degree hg (-a⁻¹)).trans dg
  have hh := h.levels a
  have hp : 0 < mass m n a b a := by
    unfold mass
    simp only [↓reduceIte]
    cases h <;> omega
  omega

theorem Mark.mass_eq [CharP K 31] (h : Mark K m n a b) (h' : Mark K r s c d)
    (hf : f ≠ 0) (df : f.natDegree ≤ 3) (hg : g ≠ 0) (dg : g.natDegree ≤ 3)
    (he : GD.Agree 10 (bin (m-1) (n-1) a b*f) (bin (r-1) (s-1) c d*g))
    (ht : t ≠ 0) : mass m n a b t = mass r s c d t := by
  have ho := (h.cut hf df).orders (h'.cut hg dg) he (-t⁻¹)
  rw [order_bin hf ht,order_bin hg ht] at ho
  have h₁ := (order_le_degree hf (-t⁻¹)).trans df
  have h₂ := (order_le_degree hg (-t⁻¹)).trans dg
  have hh := h.levels t
  have hh' := h'.levels t
  omega

theorem Mark.common (h : Mark K m n a b) (h' : Mark K r s c d)
    (he : ∀ t, t ≠ 0 → mass m n a b t = mass r s c d t) :
    m = r ∧ n = s ∧ a = c ∧ (n = 1 ∨ b = d) := by
  have hx := he a h.ne
  have hy := he c h'.ne
  have hm : m = r ∧ a = c := by
    unfold mass at hx hy
    cases h <;> cases h' <;> simp at hx hy ⊢ <;> grind
  obtain ⟨rfl,rfl⟩ := hm
  refine ⟨rfl,?_,rfl,?_⟩
  · cases h <;> cases h' <;> try rfl
    · have hh := he d (by assumption)
      simp [mass] at hh
    · have hh := he b (by assumption)
      simp [mass] at hh
  cases h with
  | mixed a b _ hb =>
    have hh := he b hb
    simp [mass] at hh
    grind
  | _ => exact .inl rfl

end J2.Pair400
