module

public import J2.RatioMoment.AtTie

/-! # A single heavy place with earlier shifts on its branch -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R U V H : Plane K} {z : K} {F : K[X]}
    {r s g M A B u v D c k e N n p j i : ℕ}

variable {f : K[X]} {J : K} {a b l L : ℕ}

open scoped Classical
variable {q w d : ℕ}

/-- Read an oriented test at a unique heavy place. The light places are
estimated individually, and earlier integral shifts are allowed. -/
theorem Heavy.read_single_at (h : Heavy r s D c B k l p q P Q f J z)
    (hp : 0 < p) (hk : 0 < k)
    (path : Shifts r s c k (center z P) (center z Q) U V)
    (g : Chart U V r s D c k) (t : Tie U V r s k a b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N)
    (hcard : B < k+k) (hsize : i+2*(p*(r*D)) < N) (hle : c*l ≤ D)
    (hw : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b 1 i N = true) :
    ∃ A B T : K[X], ∃ x : K, EndForm r s k b A B x ((b:K)*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧ A^p ∣ X^w*B^q-T := by
  have h₁ : (group f k).card ≤ 1 := by
    by_contra! hn
    have hh := (Nat.mul_le_mul_right k hn).trans_lt h.count
    omega
  have sel : Selected r s D c B k p q P Q f J z := by
    refine ⟨h.toFace,h.root,?_,h.window⟩
    intro x hx
    rcases h.masses x with he|he
    · exact (Nat.mul_le_mul_left c he).trans hle
    have hh := Cover.two_orders h.monic.ne_zero hx
    rw [h.root,he,h.degree] at hh
    omega
  have hl : (c:ℤ)*↑(p*r*l:ℕ) ≤ ↑(p*(r*D):ℕ) := by
    have ht' := Nat.mul_le_mul_left (p*r) hle
    rw [← mul_assoc,mul_comm (p*r) c,mul_assoc c,mul_assoc p r D] at ht'
    exact_mod_cast ht'
  have hr := Nat.zero_lt_of_lt h.left
  have hq : ∀ j ≤ i, Quiet (P^p) (Q^q) N j := by
    intro n hn
    refine h.window.quiet (by omega) ?_
    intro j hj prev
    obtain ⟨o,_,ho⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (by omega)))
    obtain ⟨hu,h₁',h₂'⟩ := of_decide_eq_true ho
    have hv : border (P^p) = f^(p*r) := by rw [map_pow,h.first,← pow_mul,mul_comm]
    refine sparse_ratio hv h.monic.ne_zero (Nat.mul_pos hp hr)
      ((h.source.power q).denominator hp) h₁ h.masses hu (by omega) hl
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)) hw) ?_
    intro y hy m v hm hv'
    have hy' : y = z := by
      by_contra hne
      have hh := Cover.two_orders h.monic.ne_zero hne
      rw [h.root,hy,h.degree] at hh
      omega
    subst y
    rw [mul_assoc] at hv'
    exact delayed t (Nat.mul_pos hp (Nat.mul_pos hr hk)) hm h₁' h₂'
      (sel.move hp hk (by omega) prev path hv')
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [h.root] at hG
  have hf := t.endForm g path h.first h.second (h.centered z) hG he hd' (by
    have hm := Nat.mul_pos (Nat.add_pos_left hr s) hk
    rw [← add_mul,← Nat.sub_add_cancel hm,Nat.mul_add,Nat.mul_one,ht])
  obtain ⟨T,hT,h₀,hdiv⟩ := sel.at_tie hp hk path t hf.da hi hN (by omega) hq
  exact ⟨_,_,T,_,hf,hT,h₀,hdiv⟩

theorem Heavy.read_single (h : Heavy r s D c B k l p q P Q f J z)
    (hp : 0 < p) (hk : 0 < k) (hd : D < c*k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N)
    (hcard : B < k+k) (hsize : i+2*(p*(r*D)) < N) (hle : c*l ≤ D)
    (hw : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b 1 i N = true) :
    ∃ A B T : K[X], ∃ x : K, EndForm r s k b A B x ((b:K)*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧ A^p ∣ X^w*B^q-T := by
  obtain ⟨_,_,path,g,t⟩ := (h.chart h.root hd).forced hs hab ht
  exact h.read_single_at hp hk path g t ht he hd' hi hN hcard hsize hle hw hb

end J2.RatioMoment
