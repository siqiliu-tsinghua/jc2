module

public import J2.Check.Bracket
public import J2.Check.Target

/-! # Sparse coefficient rows for a shear by a binomial in the first variable -/

@[expose] public section
open MvPolynomial
namespace J2.Check

variable {K : Type*} [Field K] {P : Plane K} {e : ℕ} {p : Table} {σ : ℕ → K}

theorem entry_sum {ι : Type*} (s : Finset ι) (f : ι → Plane K) (i j : ℕ) :
    entry (∑ a ∈ s, f a) i j = ∑ a ∈ s, entry (f a) i j :=
  coeff_sum _ _ _

theorem rectangle (hb : Bound ordinary P e) :
    P = ∑ k ∈ Finset.range (e+1), ∑ l ∈ Finset.range (e+1),
      C (entry P k l)*(x K^k*y K^l) := by
  apply MvPolynomial.ext
  intro d
  obtain ⟨i,j,rfl⟩ : ∃ i j, d = idx i j := ⟨_,_,(idx_eta d).symm⟩
  change entry P i j = entry _ i j
  simp only [entry_sum,entry_monomial,and_comm (a := _ = i),ite_and,
    Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> simp only [Finset.sum_ite_eq',Finset.mem_range,Finset.sum_const_zero]
  · split
    · rfl
    · exact entry_zero hb (by omega)
  · exact entry_zero hb (by omega)

theorem shear_monomial (z c d : K) (r s k l : ℕ) :
    subst (x K) (y K-C c*x K^r-C d*x K^s) (C z*(x K^k*y K^l)) =
      ∑ b ∈ Finset.range (l+1), ∑ a ∈ Finset.range (l-b+1),
        C (z*(l.choose b:K)*((l-b).choose a:K)*(-c)^a*(-d)^b)*
          (x K^(k+r*a+s*b)*y K^(l-b-a)) := by
  rw [map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    sub_eq_neg_add,sub_eq_neg_add (y K),add_pow]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [add_pow]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul,map_natCast,map_pow,map_neg,pow_add,pow_mul,mul_pow,neg_mul_eq_neg_mul]
  ring

def shearTerm (z : Term) (A B r s k l b a i j : ℕ) : Row :=
  if k+r*a+s*b = i ∧ l-b-a = j then
    pairRow z (A^a*B^b,(-1)^(a+b)) (↑(l.choose b)*↑((l-b).choose a))
  else []

/-- A nonzero contribution requires `k ≤ i` and `k + s*b ≤ i`. For fixed
`k,l,b`, the only possible value of `a` is `l-b-j`. When `j > l-b` even that
term vanishes by the second test in `shearTerm`. -/
def shearRow (e : ℕ) (p : Table) (A B r s i j : ℕ) : Row :=
  (List.range (e+1)).flatMap fun k =>
    if k ≤ i then
      (List.range (e+1)).flatMap fun l =>
        (List.range (l+1)).flatMap fun b =>
          if k+s*b ≤ i then shearTerm (p k l) A B r s k l b (l-b-j) i j else []
    else []

private theorem flatMap_one {n a : ℕ} {f : ℕ → Row} (ha : a ≤ n)
    (h : ∀ c ≤ n, c ≠ a → f c = []) :
    (List.range (n+1)).flatMap f = f a := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ha
    simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases he : a = n+1
    · subst a
      have hz : (List.range (n+1)).flatMap f = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro c hc
        have := List.mem_range.mp hc
        exact h c (by omega) (by omega)
      rw [hz,List.nil_append]
    rw [h _ le_rfl (Ne.symm he),List.append_nil]
    exact ih (by omega) fun c hc => h c (by omega)

private theorem shear_terms (z : Term) (A B r s k l b i j : ℕ) :
    ((List.range (l-b+1)).flatMap fun a => shearTerm z A B r s k l b a i j) =
      shearTerm z A B r s k l b (l-b-j) i j := by
  apply flatMap_one (Nat.sub_le ..)
  intro a ha hne
  rw [shearTerm,ite_eq_right]
  omega

/-- The sparse row has the same terms, in the same order, as the full expansion. -/
theorem shearRow_eq (e : ℕ) (p : Table) (A B r s i j : ℕ) :
    shearRow e p A B r s i j =
      (List.range (e+1)).flatMap fun k =>
        (List.range (e+1)).flatMap fun l =>
          (List.range (l+1)).flatMap fun b =>
            (List.range (l-b+1)).flatMap fun a =>
              shearTerm (p k l) A B r s k l b a i j := by
  unfold shearRow
  refine List.flatMap_congr fun k _ => ?_
  split
  · refine List.flatMap_congr fun l _ => List.flatMap_congr fun b _ => ?_
    rw [shear_terms]
    split
    · rfl
    rw [shearTerm,ite_eq_right]
    omega
  symm
  apply List.flatMap_eq_nil_iff.mpr
  intro l _
  apply List.flatMap_eq_nil_iff.mpr
  intro b _
  rw [shear_terms,shearTerm,ite_eq_right]
  omega

theorem shear_term (hp : Represents σ p P) (A B r s k l b a i j : ℕ) :
    rowValue σ (shearTerm (p k l) A B r s k l b a i j) =
      entry (C (entry P k l*(l.choose b:K)*((l-b).choose a:K)*
          (-value σ A)^a*(-value σ B)^b)*(x K^(k+r*a+s*b)*y K^(l-b-a))) i j := by
  rw [shearTerm,entry_monomial]
  split
  · rw [row_pair,hp]
    simp only [value_mul,value_pow,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Int.cast_neg,Int.cast_one,pow_add,neg_eq_neg_one_mul (value _ _),mul_pow]
    ring
  simp [rowValue]

theorem shear_row (hp : Represents σ p P) (hb : Bound ordinary P e) (A B r s i j : ℕ) :
    rowValue σ (shearRow e p A B r s i j) =
      entry (subst (x K) (y K-C (value σ A)*x K^r-C (value σ B)*x K^s) P) i j := by
  conv_rhs => rw [rectangle hb]
  simp only [map_sum,shear_monomial,entry_sum,shearRow_eq,row_range,shear_term hp]

end J2.Check
