module

public import J2.Local.Translate

/-!
# A finite necessary test for a local chart

Integer translations have already been eliminated. Each recursive call is
justified by a strict drop of multiplicity. The tests only discard branches
which cannot carry a pair of polynomials.
-/

@[expose] public section
namespace J2

namespace Sieve

def terminal (r s D c k : ℕ) : Bool :=
  let m := (r+s)*k-1
  let n := (r+s)*D-c
  decide (m ∣ r*n) || decide (m ∣ s*n)

def someUpTo (n : ℕ) (p : ℕ → Bool) : Bool := (List.range (n+1)).any p

theorem someUpTo_of {n i : ℕ} {p : ℕ → Bool} (hi : i ≤ n) (hp : p i = true) :
    someUpTo n p = true :=
  List.any_eq_true.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),hp⟩

def children (r s D c k : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  someUpTo k fun b =>
    decide (0 < b) &&
    someUpTo (b*D/k) fun a =>
      let d := b*D-a*k
      let e := b*c-a
      decide (0 < d ∧ 0 < a ∧ e < (r+s)*d ∧ d ∣ c*k-D ∧ ¬d ∣ e ∧ Nat.Coprime a b) &&
      (List.range k).any fun l => decide (d < e*l ∧ (b*l ≤ k ∨ l ≡ k [MOD b])) && test d e l

def survives (r s : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, D, c, k =>
    terminal r s D c k || children r s D c k (survives r s fuel)

theorem factor {m n a b i : ℕ} (he : b*n = a*m) (hd : b ∣ i) : m ∣ i*n := by
  obtain ⟨j,rfl⟩ := hd
  exact ⟨a*j,by rw [mul_right_comm,he]; ring⟩

end Sieve

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
  {r s D c k a b d e l fuel : ℕ}

theorem Cut.terminal (u : Cut r s D c k a b d e) (he : e = (r+s)*d)
    (hb : b ∣ r ∨ b ∣ s) (hc : c ≤ (r+s)*D) (hk : 0 < (r+s)*k) :
    terminal r s D c k = true := by
  have ht := u.critical_eq he hc hk
  simp only [Sieve.terminal,Bool.or_eq_true,decide_eq_true_eq]
  exact hb.imp (factor ht) (factor ht)

theorem ChildStep.accept {test : ℕ → ℕ → ℕ → Bool}
    (u : ChildStep r s D c k a b d e l) (h : test d e l = true) :
    children r s D c k test = true := by
  have hk : 0 < k := Nat.zero_lt_of_lt u.smaller
  have hw := u.weight
  have hs := u.source
  refine someUpTo_of u.denom (Bool.and_eq_true_iff.mpr ⟨decide_eq_true u.bp,?_⟩)
  refine someUpTo_of ((Nat.le_div_iff_mul_le hk).mpr (show a*k ≤ b*D by omega)) ?_
  dsimp only
  rw [show b*D-a*k = d by omega, show b*c-a = e by omega]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u.dp,u.ap,u.early,u.step,u.fractional,u.coprime⟩,
    List.any_eq_true.mpr ⟨l,List.mem_range.mpr u.smaller,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u.heavy,u.mass⟩,h⟩⟩⟩

theorem Chart.step (h : Chart P Q r s D c k) :
    (∃ a b d e, Cut r s D c k a b d e ∧ e = (r+s)*d ∧ (b ∣ r ∨ b ∣ s)) ∨
    (∃ a b d e l, ChildStep r s D c k a b d e l ∧ ∃ U V : Plane K, Chart U V r s d e l) := by
  obtain ⟨U,V,a,b,d,e,_,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact Or.inl ⟨a,b,d,e,u,he,h'.critical t u he⟩
  · obtain ⟨z,l,w,_,h₁⟩ := h'.descend t u hlt hH hm
    exact Or.inr ⟨a,b,d,e,l,w,_,_,h₁⟩

theorem Chart.survives (h : Chart P Q r s D c k) (hf : k ≤ fuel) :
    Sieve.survives r s fuel D c k = true := by
  induction fuel generalizing P Q D c k with
  | zero => have := h.kp; omega
  | succ fuel ih =>
    rw [Sieve.survives,Bool.or_eq_true]
    rcases h.step with ⟨a,b,d,e,u,he,hb⟩|⟨a,b,d,e,l,u,U,V,h'⟩
    · exact Or.inl (u.terminal he hb h.bound (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp))
    · exact Or.inr (u.accept (ih h' (Nat.le_of_lt_succ (u.smaller.trans_le hf))))

end J2
