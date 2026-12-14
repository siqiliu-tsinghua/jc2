module

public import J2.Good.Pair
public import J2.Univariate.Change

/-! # Extracting normalized polynomial powers from divisibility of local orders -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial

variable {K : Type*} [Field K] {f g : K[X]}

theorem unit_origin_mul (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) :
    (f*g).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,hf,
    ← coeff_zero_eq_eval_zero,hg,one_mul]

theorem unit_origin_pow (hf : f.coeff 0 = 1) (m : ℕ) :
    (f^m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow]

theorem orders_eq [IsAlgClosed K] (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (he : ∀ x, f.rootMultiplicity x = g.rootMultiplicity x) : f = g := by
  classical
  have h : f.roots = g.roots := Multiset.ext.mpr (fun x => by rw [count_roots,count_roots,he])
  have h₁ := (IsAlgClosed.splits f).dvd_iff_roots_le_roots (ne_zero hf) (ne_zero hg)
  have h₂ := (IsAlgClosed.splits g).dvd_iff_roots_le_roots (ne_zero hg) (ne_zero hf)
  have hd := natDegree_le_of_dvd (h₂.mpr h.ge) (ne_zero hf)
  obtain ⟨w,rfl⟩ := h₁.mpr h.le
  have hw : w.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,hf,one_mul,
      ← coeff_zero_eq_eval_zero] at hg
    exact hg
  rw [natDegree_mul (ne_zero hf) (ne_zero hw)] at hd
  rw [eq_C_of_natDegree_eq_zero (show w.natDegree = 0 by omega),hw,map_one,mul_one]

theorem order_table [DecidableEq K] (s : Finset K) (h0 : 0 ∉ s) (v : K → ℕ) :
    ∃ P : K[X], P.coeff 0 = 1 ∧ ∀ x, P.rootMultiplicity x = if x ∈ s then v x else 0 := by
  let P := ∏ a ∈ s, linear (-a⁻¹)^v a
  have hp : P.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_prod]
    exact Finset.prod_eq_one (fun a _ => by simp [linear])
  have hu (x : K) : P.rootMultiplicity x =
      ∑ a ∈ s, (linear (-a⁻¹)^v a).rootMultiplicity x := by
    unfold P
    clear hp h0
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.sum_empty,rootMultiplicity_eq_zero]
      simp [IsRoot]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,
        rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (linear_ne _))
          (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (linear_ne _)))),ih]
  have ha (x a : K) (h : a ∈ s) :
      (linear (-a⁻¹)^v a).rootMultiplicity x = if x = a then v a else 0 := by
    have hn : a ≠ 0 := by rintro rfl; exact h0 h
    rw [order_pow (linear_ne _),linear_at hn,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (C_ne_zero.mpr
        (neg_ne_zero.mpr (inv_ne_zero hn)))),rootMultiplicity_C,rootMultiplicity_X_sub_C]
    split <;> simp
  refine ⟨P,hp,?_⟩
  intro x
  rw [hu,Finset.sum_congr rfl (ha x)]
  simp

theorem power_quotient [IsAlgClosed K] (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (m : ℕ) (h : ∀ x, ∃ n : ℕ, f.rootMultiplicity x = g.rootMultiplicity x + m*n) :
    ∃ T : K[X], T.coeff 0 = 1 ∧ f = g*T^m := by
  classical
  choose v hv using h
  have h₀ : 0 ∉ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (ne_zero hf),IsRoot,← coeff_zero_eq_eval_zero,hf]
    exact one_ne_zero
  obtain ⟨T,ht,ho⟩ := order_table _ h₀ v
  refine ⟨T,ht,orders_eq hf (unit_origin_mul hg (unit_origin_pow ht m)) ?_⟩
  intro x
  rw [rootMultiplicity_mul (mul_ne_zero (ne_zero hg) (pow_ne_zero _ (ne_zero ht))),
    order_pow (ne_zero ht),ho]
  split
  · exact hv x
  next hn =>
    rw [Multiset.mem_toFinset,mem_roots (ne_zero hf)] at hn
    have he := hv x
    rw [rootMultiplicity_eq_zero hn] at he ⊢
    omega

theorem power_of_orders [IsAlgClosed K] (hf : f.coeff 0 = 1) (m : ℕ)
    (h : ∀ x, m ∣ f.rootMultiplicity x) : ∃ T : K[X], T.coeff 0 = 1 ∧ f = T^m := by
  have ho (x : K) : (1:K[X]).rootMultiplicity x = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot])
  simpa only [one_mul] using power_quotient hf (coeff_one_zero (R := K)) m (fun x => by
    simp only [ho,zero_add]
    exact h x)

theorem pow_injective {m : ℕ} [IsAlgClosed K] (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (hm : 0 < m) (h : f^m = g^m) : f = g := by
  apply orders_eq hf hg
  intro x
  have he := congrArg (fun u : K[X] => u.rootMultiplicity x) h
  rw [order_pow (ne_zero hf),order_pow (ne_zero hg)] at he
  exact Nat.eq_of_mul_eq_mul_left hm he

end J2.Good
