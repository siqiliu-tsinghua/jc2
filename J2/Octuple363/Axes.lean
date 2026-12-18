module

public import J2.Octuple363.Scale

/-! # Detecting nonzero coordinates in the two projective normalizations -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {T U : Charts K} {u v : K}


def Focus (column : Bool) (k m : ℕ) : Prop :=
  if column then m = 0 ∧ 0 < k else 0 < m

def Active (column : Bool) (T : Charts K) : Prop :=
  ∃ t k m, m ≤ 6 ∧ Focus column k m ∧ T t k m ≠ 0

def Silent (column : Bool) (F : Series K) : Prop :=
  ∀ k m, m ≤ 6 → Focus column k m → F k m = 0

variable {c : Bool}

theorem Focus.split (h : Focus c k m) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ m) :
    Focus c i j ∨ Focus c (k-i) (m-j) := by
  cases c <;> simp only [Focus,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem Silent.move (h : Silent c F) (hm : m ≤ 6) (hp : Focus c k m)
    (hg : ∀ i j, i+j < k+m → j ≤ 6 → Focus c i j → G i j = 0) :
    productRow F G k m = F 0 0*G k m := by
  have he (i j : ℕ) (hi : i ≤ k) (hj : j ≤ m) (hne : i+j ≠ 0) :
      Fold.coeffs (K := K) (fun _ _ _ _ => 1) i j (k-i) (m-j) * F i j * G (k-i) (m-j) = 0 := by
    rcases hp.split hi hj with ht|ht
    · rw [h i j (by omega) ht,mul_zero,zero_mul]
    rw [hg _ _ (by omega) (by omega) ht,mul_zero]
  rw [productRow,Fold.row,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [Fold.coeffs]
    intro j hj hne
    exact he 0 j (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (by omega)
  intro i hi hne
  exact Finset.sum_eq_zero fun j hj =>
    he _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (by omega)

theorem Silent.product (h : Silent c F) (g : Silent c G) : Silent c (productRow F G) := by
  intro k m hm hp
  rw [h.move hm hp (fun _ _ _ => g _ _),g _ _ hm hp,mul_zero]

theorem Scheme.inactive (h : Scheme T) (hf : Silent c (T 0)) (hg : Silent c (T 1))
    (he : c = false → T 15 1 3 = 0) : ¬ Active c T := by
  have hpow (s : ℕ) (hs : s ≤ 10) : Silent c (T s) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases h₁ : s ≤ 1
      · interval_cases s
        · exact hf
        exact hg
      have hl : 2 ≤ s := by omega
      have ht : (pair s).1 < s ∧ (pair s).2 < s := by interval_cases s <;> decide
      intro k m hm hp
      by_contra hn
      have hc : Cut 4 k m := by
        simpa [Cell,show s ≠ 0 by omega,show s ≠ 1 by omega,hs] using h.sparse s k m hm hn
      exact hn ((h.link _ hl hs _ _ hc).trans (((ih _ ht.1 (by omega)).product
        (ih _ ht.2 (by omega))) k m hm hp))
  rintro ⟨t,k,m,hm,hp,hn⟩
  by_cases hs : t ≤ 10
  · exact hn (hpow _ hs k m hm hp)
  have hcell := h.sparse t k m hm hn
  by_cases hu : t ≤ 14
  · let n := t-10
    have ht : 10+n = t := by dsimp [n]; omega
    have hr : 1 ≤ n := by omega
    have hr' : n ≤ 4 := by omega
    have hw : Silent c (T t) := by
      intro i j
      induction eq : i+j using Nat.strong_induction_on generalizing i j with
      | h a ih =>
        intro hj hi
        by_contra hn'
        have hc : Cut n i j := by
          simpa [Cell,show t ≠ 0 by omega,show t ≠ 1 by omega,hs,hu] using h.sparse t i j hj hn'
        have ha := h.divide n hr hr' i j hc
        rw [ht,(hpow (2+n) (by omega)).move hj hi (fun x y hlt =>
          ih (x+y) (by omega) x y rfl),h.origin (by omega),one_mul] at ha
        exact hn' (ha.symm.trans (hpow _ (by omega) _ _ hj hi))
    exact hn (hw k m hm hp)
  simp only [Cell,show t ≠ 0 by omega,show t ≠ 1 by omega,hs,hu,ite_false] at hcell
  obtain ⟨rfl,rfl,rfl⟩ := hcell
  exact hn (he (by cases c <;> simp_all [Focus]))

end J2.Octuple363
