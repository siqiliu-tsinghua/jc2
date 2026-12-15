module

public import J2.EightCycles.Power
public import Mathlib.Algebra.CharP.Lemmas

/-! # Frobenius takes a vanishing weighted sum to the next row -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Check.Packed

variable {K ι : Type*} [Field K] {s : Finset ι} {a b : ι → K} {t : K}
    {r l u : Row} {rs : List Row} {p : ℕ} {f : Word}

def Silent (s : Finset ι) (a b : ι → K) (l : Row) : Prop :=
  ∑ i ∈ s, b i * atPoint (a i) l = 0

def applyRows (t : K) : Row → List Row → K
  | k::ks, r::rs => k*atPoint t r + applyRows t ks rs
  | _, _ => 0

def combine : Row → List Row → Word
  | k::ks, r::rs => plus (prod (lit k) (word r)) (combine ks rs)
  | _, _ => lit 0

theorem combine_ok (t : K) (l : Row) (rs : List Row) :
    Encodes t (combine l rs) (applyRows t l rs) := by
  induction l generalizing rs with
  | nil => exact word_zero _
  | cons i l ih =>
    cases rs with
    | nil => exact word_zero _
    | cons r rs => exact ((constant _ _).mul (at_ok t r)).add (ih _)

theorem sum_zero (h : ∀ r ∈ rs, Silent s a b r) (l : Row) :
    ∑ i ∈ s, b i*applyRows (a i) l rs = 0 := by
  induction l generalizing rs with
  | nil => simp [applyRows]
  | cons k l ih =>
    cases rs with
    | nil => simp [applyRows]
    | cons r rs =>
      simp only [applyRows,mul_add,Finset.sum_add_distrib,
        ih (fun j hj => h j (List.mem_cons_of_mem r hj)),add_zero]
      simp_rw [mul_left_comm _ (k:K),← Finset.mul_sum]
      rw [show ∑ i ∈ s, b i*atPoint (a i) r = 0 from h _ List.mem_cons_self,mul_zero]

def monomial : ℕ → Word
  | 0 => lit 1
  | n+1 => prod (monomial n) indet

theorem monomial_ok (t : K) (n : ℕ) : Encodes t (monomial n) (t^n) := by
  induction n with
  | zero => rw [pow_zero]; exact word_one _
  | succ n ih => rw [pow_succ]; exact ih.mul (variable_word _)

variable [CharP K p]

theorem moment {n : ℕ} (hp : 0 < p) (h : ∀ r ∈ rs, Silent s a b r)
    (he : equal p (lit 0) (combine l rs) (monomial n) [] = true) :
    ∑ i ∈ s, b i*a i^n = 0 := by
  have hx (t : K) := equal_ok hp (word_zero t) (combine_ok t l rs) (monomial_ok t n) he
  simp_rw [← hx]
  exact sum_zero h l

theorem Silent.next [Fact p.Prime] {q pow : Row} {cs : List (Row × Row)}
    (h : Silent s a b l) (hf : ∀ i ∈ s, Encodes (a i) f 0)
    (hv : ∀ i ∈ s, b i^p = b i*atPoint (a i) u)
    (ht : raised p f (word l) p (word pow) cs = true)
    (he : equal p f (prod (word u) (word pow)) (word r) q = true) :
    Silent s a b r := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  unfold Silent at *
  have hh := congrArg (_root_.frobenius K p) h
  rw [map_sum,map_zero] at hh
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hh
  have hw := at_ok (a i) pow
  rw [raised_ok hp (hf i hi) (at_ok _ _) hw ht] at hw
  change _ = (b i*atPoint (a i) l)^p
  rw [mul_pow,hv i hi,mul_assoc,
    equal_ok hp (hf i hi) ((at_ok _ u).mul hw) (at_ok _ r) he]

end J2.EightCycles
