module

public import J2.NinePair.Clock
public import J2.NinePair.Units

/-! # Incompatible fourth and ninth powers for both columns of height twenty-one -/

@[expose] public section
noncomputable section
namespace J2.NinePair
open Polynomial IsLocalRing Ninefold

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {a b z v u J t : K}
    {f g L A B T : K[X]} {m n i j d : ℕ}
open scoped Classical

section ResidueField

variable [CharP K 11]

private theorem clash (hp : 5*z^4-22*z^3+44*z^2-22*z+5 = 0)
    (he : z^9*a+b = 0) (ha : a^2 = 1) (hb : b^2 = 1) : False := by
  have h₁ : (11:K) = 0 := by rw [← Nat.cast_ofNat,CharP.cast_eq_zero _ 11]
  have h₅ : (5:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 11]; decide
  have h₄ : z^4 = -1 := by
    apply mul_left_cancel₀ h₅
    linear_combination hp + (2*z^3-4*z^2+2*z)*h₁
  have h₉ : z^9 = z := by rw [show z^9 = (z^4)^2*z by ring,h₄]; ring
  rw [h₉] at he
  have hh : z^2 = 1 := by linear_combination (z*a-b)*he-z^2*ha+hb
  apply two_ne (K := K)
  linear_combination h₄-(z^2+1)*hh

end ResidueField

private theorem incompatible {O : ValuationSubring K} [CharP (ResidueField O) 11]
    (hb : b ≠ 0) (hp : 5*a^4-22*a^3*b+44*a^2*b^2-22*a*b^3+5*b^4 = 0)
    {s t : O} (hs : (residue O s)^2 = 1) (ht : (residue O t)^2 = 1)
    (hv : a^9*O.subtype s+b^9*O.subtype t = 0) (hm : a/b ∈ O) : False := by
  let r : O := ⟨a/b,hm⟩
  have hr : O.subtype r * b = a := div_mul_cancel₀ _ hb
  have h₁ : 5*r^4-22*r^3+44*r^2-22*r+5 = 0 := by
    apply O.subtype_injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    apply mul_right_cancel₀ (pow_ne_zero 4 hb)
    rw [← hr] at hp
    linear_combination hp
  have h₂ : r^9*s+t = 0 := by
    apply O.subtype_injective
    simp only [map_add,map_mul,map_pow,map_zero]
    apply mul_right_cancel₀ (pow_ne_zero 9 hb)
    rw [← hr] at hv
    linear_combination hv
  exact clash (z := residue O r)
    (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg (residue O) h₁)
    (by simpa only [map_add,map_mul,map_pow,map_zero] using congrArg (residue O) h₂) hs ht

variable [CharZero K] [IsAlgClosed K]

theorem Pair.impossible (h : Pair a b J v) : False := by
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 11)
  obtain ⟨c,e,hc,he,h₁⟩ := h.first.units h.source O
  obtain ⟨d,f,hd,hf,h₂⟩ := h.second.units h.source O
  let s := e^5*d^22
  let t := f^5*c^22
  have hs : (residue O s)^2 = 1 := by
    rcases he with he|he <;> norm_num [s,map_pow,he,hd]
  have ht : (residue O t)^2 = 1 := by
    rcases hf with hf|hf <;> norm_num [t,map_pow,hf,hc]
  have eq : (a^3*(a-b)^9)^3*O.subtype s = (b^3*(b-a)^9)^3*O.subtype t := by
    unfold s t
    rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow]
    apply mul_left_cancel₀ (pow_ne_zero 5 h.source)
    generalize (a-b)^9 = x at h₁ ⊢
    generalize (b-a)^9 = y at h₂ ⊢
    linear_combination ((b^3*y)^3*(O.subtype f)^5)*h₁ - ((a^3*x)^3*(O.subtype e)^5)*h₂
  have hv : a^9*O.subtype s+b^9*O.subtype t = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 27 (sub_ne_zero.mpr h.apart))
    rw [show b-a = -(a-b) by ring] at eq
    generalize a-b = x at eq ⊢
    linear_combination eq
  rcases O.mem_or_inv_mem (a/b) with hm|hm
  · exact incompatible h.right h.position hs ht hv hm
  rw [inv_div] at hm
  exact incompatible h.left (by linear_combination h.position) ht hs (by rw [add_comm]; exact hv) hm

theorem exclude (g : Routed P Q H z 2 3 91 21 91 21 5 1 14 4 9 ⟨91,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := input g.toBranch g.centered (by decide) (by decide)
  exact h.impossible

theorem at378 (g : Routed P Q H z 2 3 105 21 91 21 5 1 14 4 9 ⟨91,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := input g.toBranch g.centered (by decide) (by decide)
  exact h.impossible

end J2.NinePair
