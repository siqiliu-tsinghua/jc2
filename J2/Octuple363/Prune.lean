module

public import J2.Octuple363.Products

/-! # Testing the last weighted relations after individual parameters vanish -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K} {T : Charts K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


def erased (xs : List ℕ) (m : ℕ) := xs.any fun x => x != 0 && m%x == 0

def prune (xs : List ℕ) (e : Expr) := e.filter fun t => !(erased xs t.1)

def Gone (σ : ℕ → K) (xs : List ℕ) := ∀ m ∈ xs, value σ m = 0

variable {xs : List ℕ}

theorem extend (h : Gone σ xs) (v : value σ m = 0) : Gone σ (m :: xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ht
  · exact v
  exact h a ht

theorem erased_ok (h : Gone σ xs) (ht : erased xs m = true) : value σ m = 0 := by
  obtain ⟨y,hy,hv⟩ := List.any_eq_true.mp ht
  rw [Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero hv.2
  rw [value_mul,h _ hy,zero_mul]

theorem prune_ok (h : Gone σ xs) (ha : Holds σ A u) : Holds σ (prune xs A) u := by
  induction A generalizing u with
  | nil => exact ha
  | cons a l ih =>
    obtain ⟨m,y⟩ := a
    obtain ⟨t,w,ht,hw,rfl⟩ := ha
    by_cases hh : erased xs m = true
    · rw [erased_ok h hh,zero_mul,zero_add]
      simpa only [prune,List.filter_cons,hh,Bool.not_true,Bool.false_eq_true,ite_false] using ih hw
    simpa only [prune,List.filter_cons,show erased xs m = false from Bool.eq_false_iff.mpr hh,
      Bool.not_false,ite_true] using
      (show Holds σ ((m,y)::prune xs l) (value σ m*t+w) from ⟨t,w,ht,ih hw,rfl⟩)

theorem swept (h : Gone σ xs) (ha : Holds σ A u) (ht : A.all (fun t => erased xs t.1) = true) :
    u = 0 := by
  induction A generalizing u with
  | nil => exact ha
  | cons a l ih =>
    obtain ⟨m,y⟩ := a
    obtain ⟨t,w,ht',hw,rfl⟩ := ha
    rw [List.all_cons,Bool.and_eq_true] at ht
    rw [erased_ok h ht.1,ih hw ht.2,zero_mul,zero_add]

def depend (D : Data) (xs : List ℕ) :=
  (List.range 2).all fun t => (List.range 10).all fun k => (List.range' 1 6).all fun m =>
    (slot D t k m).all fun e => erased xs e.1

variable {D : Data}

theorem dependent (h : Scheme T) (hs : Products T D 14) (g : Gone (assign T) xs)
    (hv : depend D xs = true) {t : ℕ} (ht : t < 2) : Silent false (T t) := by
  intro k m hm hp
  have hl : 0 < m := hp
  by_contra hn
  have hk := (h.sparse t k m hm hn).small hm
  exact hn (swept g (hs t (by omega) k m hm)
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hv t (List.mem_range.mpr ht))
      k (List.mem_range.mpr (by omega))) m (List.mem_range'_1.mpr (by omega))))

def sumRows (L : Lines) : List (ℕ × Codes) → Terms
  | [] => .nil
  | (i,w)::s => accumulate (L i) (term w) (sumRows L s)

def finish (d : ℕ) (L : Lines) (xs : List ℕ) (x e : ℕ)
    (ws : List (ℕ × Codes)) (q : Codes) :=
  trees (Terms.collect [(x^e,lit 1)] (Terms.collect (Check.Packed.scale 1 (word d) (term q))
    (sumRows (fun i => prune xs (L i)) ws)))

variable {L : Lines} {ws : List (ℕ × Codes)} {x e : ℕ}

theorem sum_ok (h : ∀ i, Holds σ (L i) 0) (ws : List (ℕ × Codes)) :
    Rep σ (sumRows L ws) 0 := by
  induction ws with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,w⟩ := a
    have ht := accumulated ih (h i) (term_ok σ w)
    rw [mul_zero,zero_add] at ht
    exact ht

theorem finish_ok [CharP K 59] (h : ∀ i, Holds σ (L i) 0) (hd : root σ n = 0)
    (g : Gone σ xs) (ht : finish n L xs x e ws q = true) : value σ x = 0 := by
  have he := (sum_ok (fun i => prune_ok g (h i)) ws).collect ((term_ok σ q).scale 1 (word_ok σ n))
  rw [hd,mul_zero,zero_mul,zero_add] at he
  have hz := trees_ok (inserted he (atom σ (x^e))) ht
  rw [Check.value_pow] at hz
  exact eq_zero_of_pow_eq_zero hz

end Verify

end J2.Octuple363
