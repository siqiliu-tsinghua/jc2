module

public import J2.Octuple363.Words
public import J2.Check.PackedTree

/-! # Checked sums of products over the angular parameter -/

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


abbrev Rep (σ : ℕ → K) := Terms.Represents σ 2

def accumulate (p : Expr) : Expr → Terms → Terms
  | [],t => t
  | (m,b)::q,t => Terms.collect (Check.Packed.scale m b p) (accumulate p q t)

def trees : Terms → Bool
  | .nil => true
  | .node l _ b r => testWord b && trees l && trees r

variable {s : Terms} {w : K}

theorem accumulated (hs : Rep σ s w) (ha : Holds σ A u) (hb : Holds σ B v) :
    Rep σ (accumulate A B s) (v*u+w) := by
  induction B generalizing v with
  | nil => rw [show v = 0 from hb,zero_mul,zero_add]; exact hs
  | cons t l ih =>
    obtain ⟨m,b⟩ := t
    obtain ⟨x,y,hx,hy,rfl⟩ := hb
    rw [add_mul,add_assoc]
    exact (ih hy).collect (ha.scale m hx)

theorem trees_ok [CharP K 59] (h : Rep σ s w) (ht : trees s = true) : w = 0 := by
  induction s generalizing w with
  | nil => exact h
  | node l m b r hl hr =>
    obtain ⟨u,v,z,hu,hv,hz,rfl⟩ := h
    simp only [trees,Bool.and_eq_true] at ht
    rw [checked_word hu ht.1.1,hl hv ht.1.2,hr hz ht.2,mul_zero,zero_add,zero_add]

theorem inserted (h : Rep σ s 0) (ha : Holds σ A u) :
    Rep σ (Terms.collect A s) u := by
  simpa only [add_zero,Rep] using h.collect ha

end Verify

end J2.Octuple363
