module

public import J2.Fold.Reduction
public import J2.Octuple363.Bands
public import J2.Check.PackedRow

/-! # Packed arithmetic in the angular parameter -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


abbrev Holds (σ : ℕ → K) := Means σ 2

def word (n : ℕ) :=
  if n < 64 then lit n else if n = 64 then indet else Bands.load 128 n
def term (c : Codes) : Expr := c.map fun t => (t.1,word t.2)
def root (σ : ℕ → K) (a : ℕ) :=
  if a < 64 then (a:K) else if a = 64 then value σ 2 else
    Classical.choose (Bands.load_ok (value σ 2) (by decide : 128 ≤ 256) a)
def run (σ : ℕ → K) : Codes → K
  | [] => 0
  | (m,a)::c => value σ m * root σ a + run σ c

def litWord (c : ℤ) := lit (c%59).toNat
def coeff (c : ℤ) (A : Expr) := Check.Packed.scale 1 (litWord c) A
def minus (A B : Expr) := merge A (coeff (-1) B)
def total (n : ℕ) (f : ℕ → Expr) :=
  (List.range n).foldr (fun i s => merge (f i) s) []
def testWord (a : Word) := decide (a.2 < base) && Check.Lanes.fast 59 330 a.1
def test (s : Expr) := s.all fun t => testWord t.2
def valid (d : ℕ) (s : Expr) (q : Codes) :=
  test (merge s (Check.Packed.scale 1 (word d) (term q)))

theorem word_ok (σ : ℕ → K) (n : ℕ) : Encodes (value σ 2) (word n) (root σ n) :=
  by
    unfold root word
    split_ifs
    · exact constant _ _
    · exact variable_word _
    exact Classical.choose_spec (Bands.load_ok (value σ 2) (by decide : 128 ≤ 256) n)

theorem term_ok (σ : ℕ → K) (s : Codes) : Holds σ (term s) (run σ s) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨m,b⟩ := t
    exact ⟨_,_,word_ok _ _,ih,rfl⟩

theorem term_const (σ : ℕ → K) (a : ℕ) : Holds σ (term [(1,a)]) (root σ a) := by
  simpa [run,value_one] using term_ok σ [(1,a)]

theorem atom (σ : ℕ → K) (m : ℕ) : Holds σ [(m,lit 1)] (value σ m) := by
  simpa using Means.atom (σ := σ) (k := 2) m (word_one _)

theorem total_ok {f : ℕ → Expr} {a : ℕ → K} (h : ∀ i < n, Holds σ (f i) (a i)) :
    Holds σ (total n f) (∑ i ∈ Finset.range n, a i) := by
  suffices aux : ∀ l : List ℕ, (∀ i ∈ l, Holds σ (f i) (a i)) →
      Holds σ (l.foldr (fun i s => merge (f i) s) []) (l.map a).sum by
    rw [← Fold.list_range]
    exact aux _ fun i hi => h _ (List.mem_range.mp hi)
  intro l hl
  induction l with
  | nil => rfl
  | cons i l ih =>
    simpa only [List.map_cons,List.sum_cons,List.foldr_cons] using
      (hl i List.mem_cons_self).merge (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))

variable [CharP K 59]

theorem coeff_ok (c : ℤ) (h : Holds σ A u) : Holds σ (coeff c A) (c*u) := by
  have hc : Encodes (value σ 2) (litWord c) (c:K) := by
    rw [← char_cast (by decide : 0 < 59) c]
    exact constant _ _
  simpa [value_one,Holds,coeff] using h.scale 1 hc

theorem minus_ok (h : Holds σ A u) (g : Holds σ B v) : Holds σ (minus A B) (u-v) := by
  simpa [sub_eq_add_neg,Holds,minus] using h.merge (coeff_ok (-1) g)

theorem checked_word {a : Word} (h : Encodes (value σ 2) a u) (hc : testWord a = true) : u = 0 := by
  obtain ⟨f,h₁,h₂,rfl⟩ := h
  rw [testWord,Bool.and_eq_true,decide_eq_true_eq,← h₁,← h₂] at hc
  exact eval_zero _ _ hc.1 (Check.Lanes.fast_ok (by decide : 59 ≤ 64) hc.2)

theorem checked (h : Holds σ A u) (hc : test A = true) : u = 0 := by
  induction A generalizing u with
  | nil => exact h
  | cons t s ih =>
    obtain ⟨n,b⟩ := t
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [test,List.all_cons,Bool.and_eq_true] at hc
    rw [checked_word hb hc.1,ih hy hc.2,mul_zero,zero_add]

theorem verified (hd : root σ n = 0) (h : Holds σ A u) (hc : valid n A q = true) :
    u = 0 := by
  have ht := checked (h.merge ((term_ok σ q).scale 1 (word_ok σ n))) hc
  simpa only [hd,mul_zero,zero_mul,add_zero] using ht

end Verify

end J2.Octuple363
