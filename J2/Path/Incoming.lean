module

public import J2.Path.Negative

/-! # A finite test for a chain from a light vertex to the vertical axis -/

@[expose] public section
namespace J2
namespace Sieve

/-- The two coordinates of the preceding slope are kept to check strictness. -/
def incoming : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, M, B, _, _ => decide (M = 0 ∧ 0 < B)
  | fuel+1, M, B, a, b =>
    if M = 0 then decide (0 < B) else
      decide (M+2*B.gcd M ≤ B) &&
      (List.range M).any fun p =>
        (List.range B).any fun q =>
          let l := (M-p).gcd (B-q)
          let u := (M-p)/l
          let v := (B-q)/l
          let w := u*B-v*M
          decide (p < q ∧ u < v ∧ a*u < b*v ∧ u ≤ w ∧ w+M < B) &&
          (decide (w ∣ q-p) || someUpTo l fun i => decide (0 < i ∧ w ∣ (v-u)*i)) &&
          incoming fuel p q v u

def lowerOK (M B : ℕ) := incoming M M B 1 1

theorem incoming_zero {B : ℕ} (hb : 0 < B) (n a b : ℕ) :
    incoming n 0 B a b = true := by cases n <;> simp [incoming,hb]

end Sieve
open Sieve

variable {K : Type*} [Field K] {P Q : Plane K}
  {r s g n M B p q u v l a b : ℕ}

theorem Segment.primitive_pair (h : Segment P r M B p q u v l) :
    (M-p).gcd (B-q) = l ∧ (M-p)/l = u ∧ (B-q)/l = v := by
  rw [h.width,h.rise,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.gcd_mul_right,
    h.primitive.gcd_eq_one,one_mul,Nat.mul_div_cancel _ h.pos,Nat.mul_div_cancel _ h.pos]
  exact ⟨rfl,rfl,rfl⟩

variable [CharZero K] [IsAlgClosed K]

theorem Rising.incoming (h : Rising P r M B u v) (hc : u.Coprime v) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hlt : M < B)
    (hab : a*u < b*v) (hn : M ≤ n) : Sieve.incoming n M B a b = true := by
  induction n generalizing M B a b u v with
  | zero => simp [Sieve.incoming,show M = 0 by omega,show 0 < B by omega]
  | succ n ih =>
    by_cases h₀ : M = 0
    · rw [h₀]; exact incoming_zero (by omega) _ _ _
    obtain ⟨p,q,l,ht⟩ := h.segment hc hk hd
    obtain ⟨hu,hw,hw',hg,hp,hdiv⟩ := ht.negative_data hk hd hlt
    obtain ⟨hl,he,hf⟩ := ht.primitive_pair
    rw [Sieve.incoming,ite_eq_right h₀,Bool.and_eq_true]
    refine ⟨decide_eq_true hg,List.any_eq_true.mpr ⟨p,List.mem_range.mpr ht.left,
      List.any_eq_true.mpr ⟨q,List.mem_range.mpr ht.low,?_⟩⟩⟩
    dsimp only
    rw [hl,he,hf,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true ⟨hp,hu,hab,hw,hw'⟩,?_⟩,?_⟩
    · rw [Bool.or_eq_true]
      rcases hdiv with h₁|⟨i,hi,h₂⟩
      · exact Or.inl (decide_eq_true h₁)
      exact Or.inr (someUpTo_of hi (decide_eq_true h₂))
    · by_cases h₁ : 0 < p
      · obtain ⟨i,j,hc',h',hs⟩ := ht.previous hk hd.left_pos h₁
        exact ih h' hc' hp hs (by have := ht.left; omega)
      rw [show p = 0 by omega]
      exact incoming_zero (by omega) _ _ _

theorem Rising.lowerOK {u v : ℤ} (h : Rising P r M B u v) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hlt : M < B) :
    Sieve.lowerOK M B = true := by
  obtain ⟨i,j,hc,h'⟩ := Opposite.primitive h
  have hs := Opposite.slope h' hk hd hlt hc
  exact h'.incoming hc hk hd hlt (by simpa) le_rfl

theorem Segment.lowerOK (h : Segment P r M B p q u v l) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (hlt : p < q) :
    Sieve.lowerOK p q = true := by
  by_cases hp : 0 < p
  · obtain ⟨_,_,ht⟩ := h.toRising.prev hk hp hd.left_pos h.level h.bottom
    exact ht.lowerOK hk hd hlt
  rw [show p = 0 by omega]
  exact incoming_zero (by omega) _ _ _

end J2
