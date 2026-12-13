module

public import J2.Local.GridEnd
public import J2.Local.Orbit

/-!
# Testing the zero root and a nonzero root at the same cut

A nontrivial split contains at least one nonzero root. If the zero root
is light we choose a heavy nonzero root. At a nonzero root the first
coordinate keeps the common divisor of the two new grid parameters.
-/

@[expose] public section
namespace J2

namespace Sieve

def orbit (k d e a b A B l : ℕ) (test : ℕ → ℕ → ℕ → Bool) (j : ℕ) : Bool :=
  decide (0 < j ∧ e*j ≠ d) &&
    someUpTo ((k-l)/b/j) (fun q => decide (0 < q ∧ B ∣ (a+b*A)*q)) &&
    (decide (e*j < d) || test 0 (Nat.gcd (a+b*A) (b*B)) j)

def orders (k d e a b A B : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range k).any fun l =>
    decide (l ≡ k [MOD b] ∧ e*l ≠ d) &&
    (decide (e*l < d) || test (a+b*A) (b*B) l) &&
    (decide (¬d ∣ e*l) ||
      (List.range k).any fun i => decide (¬d ∣ e*i) && orbit k d e a b A B l test i) &&
    (List.range k).any fun j =>
      decide (d < e*l ∨ d < e*j) && orbit k d e a b A B l test j &&
        (decide (j ∣ k-l) ||
          (List.range k).any fun i => decide (¬j ∣ i) && orbit k d e a b A B l test i)

def splits (r s D c k A B : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  someUpTo k fun b =>
    decide (0 < b) &&
    someUpTo (b*D/k) fun a =>
      let d := b*D-a*k
      let e := b*c-a
      decide (0 < d ∧ 0 < a ∧ e < (r+s)*d ∧ d ∣ c*k-D ∧ ¬d ∣ e ∧ Nat.Coprime a b) &&
      orders k d e a b A B (test d e)

def gridTree (r s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, D, c, A, B, k =>
    gridEnd r s D c A B k || splits r s D c k A B (gridTree r s fuel)

end Sieve

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {r s D c k a b d e l j A B fuel : ℕ} {t τ : ℤ}

theorem ChildStep.accept_grid {test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (u : ChildStep r s D c k a b d e l) (h : orders k d e a b A B (test d e) = true) :
    splits r s D c k A B test = true := by
  have hk : 0 < k := Nat.zero_lt_of_lt u.smaller
  have hw := u.weight
  have hs := u.source
  refine someUpTo_of u.denom (Bool.and_eq_true_iff.mpr ⟨decide_eq_true u.bp,?_⟩)
  refine someUpTo_of ((Nat.le_div_iff_mul_le hk).mpr (show a*k ≤ b*D by omega)) ?_
  dsimp only
  rw [show b*D-a*k = d by omega, show b*c-a = e by omega]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u.dp,u.ap,u.early,u.step,u.fractional,u.coprime⟩,h⟩

omit [CharZero K] in
theorem nonzero_order {f : Polynomial K} (hf : f ≠ 0)
    (h : f.rootMultiplicity 0 < f.natDegree) :
    ∃ z : K, z ≠ 0 ∧ 0 < f.rootMultiplicity z := by
  open Polynomial in
    obtain ⟨g,he,hg⟩ := order_factor hf 0
    have hn : g ≠ 0 := fun h => hg (by rw [h,eval_zero])
    have ht := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hn,natDegree_pow,
      natDegree_X_sub_C,mul_one] at ht
    obtain ⟨z,hr⟩ := IsAlgClosed.exists_root g
      (by simp [degree_eq_natDegree hn,show g.natDegree ≠ 0 by omega])
    refine ⟨z,fun hz => hg (by subst z; exact hr),(rootMultiplicity_pos hf).mpr ?_⟩
    rw [he,IsRoot.def,eval_mul,hr.eq_zero,mul_zero]

theorem Chart.gridTree (h : Chart P Q r s D c k) (hp : Grid P A B t)
    (hq : Grid Q A B τ) (hf : k ≤ fuel) :
    Sieve.gridTree r s fuel D c A B k = true := by
  induction fuel generalizing P Q D c A B t τ k with
  | zero => have := h.kp; omega
  | succ fuel ih =>
    rw [Sieve.gridTree,Bool.or_eq_true]
    obtain ⟨U,V,a,b,d,e,path,h',w,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
    · obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
      exact Or.inl (h'.gridEnd w u he hp' hq')
    obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
    obtain ⟨S,hc,_⟩ := h'.clock w u hH
    obtain ⟨z,m,step,hz,_⟩ := h'.descend w u hlt hH hm
    refine Or.inr (step.accept_grid ?_)
    let o := fun z : K => (col H).rootMultiplicity z
    have small (z : K) : o z < k :=
      lt_of_le_of_ne ((order_le_degree (col H) z).trans_eq (hH.degree w.bp)) (hm z)
    have enough (z : K) : o z ≤ fuel := Nat.le_of_lt_succ ((small z).trans_le hf)
    have zeroClass : o 0 ≡ k [MOD b] := by
      dsimp [o]
      rw [row_order_zero]
      exact hH.column_class w.coprime
        (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (hH.col_ne w.bp))
    have pick : ∃ x : K, x ≠ 0 ∧ 0 < o x ∧ (d < e*o 0 ∨ d < e*o x) := by
      by_cases hh : d < e*o 0
      · obtain ⟨x,hx,hy⟩ := nonzero_order (hH.col_ne w.bp) ((small 0).trans_eq (hH.degree w.bp).symm)
        exact ⟨x,hx,hy,Or.inl hh⟩
      · have hz' : d < e*o z := by unfold o; rw [hz]; exact step.heavy
        exact ⟨z,fun he => hh (he ▸ hz'),Nat.pos_of_mul_pos_left (u.dp.trans hz'),Or.inr hz'⟩
    have test (x : K) (hx : x ≠ 0) (hy : 0 < o x) :
        orbit k d e a b A B (o 0) (gridTree r s fuel d e) (o x) = true := by
      obtain ⟨q,hq,hk,hd⟩ := hp'.joint hH w.coprime w.bp h.rp hx hy
      have hqb : q ≤ (k-o 0)/b/o x := by
        rw [Nat.le_div_iff_mul_le hy,Nat.le_div_iff_mul_le w.bp,mul_comm _ b,← mul_assoc]
        exact hk
      simp only [orbit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      refine ⟨⟨⟨hy,hc.no_resonance x⟩,someUpTo_of hqb (decide_eq_true ⟨hq,hd⟩)⟩,?_⟩
      rcases (hc.no_resonance x).lt_or_gt with hl|hl
      · exact Or.inl hl
      exact Or.inr (ih (h'.child w u hH x rfl hl) (hp'.other_child w.first x)
        (hq'.other_child w.second x) (enough x))
    obtain ⟨x,hx,hy,hh⟩ := pick
    refine List.any_eq_true.mpr ⟨o 0,List.mem_range.mpr (small 0),?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨zeroClass,hc.no_resonance 0⟩,?_⟩,?_⟩,List.any_eq_true.mpr ⟨o x,List.mem_range.mpr (small x),?_⟩⟩
    · rcases (hc.no_resonance 0).lt_or_gt with hl|hl
      · exact Or.inl hl
      exact Or.inr (ih (h'.child w u hH 0 rfl hl) (hp'.zero_child w.first)
        (hq'.zero_child w.second) (enough 0))
    · have hn : ¬∀ y : K, d ∣ e*o y := by
        intro hall
        obtain ⟨y,hy⟩ := hc.integral_orders (by rw [hH.degree w.bp]; exact h.kp) hall
        exact hm y (hy.trans (hH.degree w.bp))
      push Not at hn
      obtain ⟨y,hy⟩ := hn
      by_cases hz₀ : y = 0
      · exact Or.inl (hz₀ ▸ hy)
      have hp : 0 < o y := Nat.pos_of_ne_zero fun hz => hy (by rw [hz,mul_zero]; exact dvd_zero _)
      exact Or.inr (List.any_eq_true.mpr ⟨o y,List.mem_range.mpr (small y),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hy,test _ hz₀ hp⟩⟩)
    · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      refine ⟨⟨hh,test _ hx hy⟩,?_⟩
      by_cases hd : ∀ y : K, y ≠ 0 → o x ∣ o y
      · have ht := mass_dvd (hH.col_ne w.bp) hd
        rw [hH.degree w.bp] at ht
        exact Or.inl ht
      push Not at hd
      obtain ⟨y,hy,hn⟩ := hd
      have hp : 0 < o y := Nat.pos_of_ne_zero fun hz => hn (by rw [hz]; exact dvd_zero _)
      exact Or.inr (List.any_eq_true.mpr ⟨o y,List.mem_range.mpr (small y),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hn,test _ hy hp⟩⟩)

end J2
