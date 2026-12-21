module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualLayer

/-! # Read the residue of the retained coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Narrow Check.Box
namespace Dual

variable {ξ : Point K} {P Q : Polynomial ℕ} {l m : ℕ}


def supported (n : ℕ) (t : Terms) := ∀ p ∈ t, allowed n p.1

instance (n) (t : Terms) : Decidable (supported n t) := by unfold supported; infer_instance

theorem store_terms (ξ : Point K) (t : Terms) (ht : supported n t) :
    Stores ξ n (codes t) (Seven.coeffs ξ t) := by
  induction t with
  | nil =>
    rw [show codes [] = Seven.atom 0 0 from rfl]
    simpa only [Seven.coeffs,Nat.cast_zero,zero_mul] using store_atom ξ 0 0 (allowed.zero n)
  | cons a l ih =>
    obtain ⟨m,i⟩ := a
    rw [codes_cons]
    exact (store_atom ξ m i (ht (m,i) List.mem_cons_self)).add
      (ih fun p h => ht p (List.mem_cons_of_mem _ h))

section Origin
variable (hs : ξ.Small O)
include hs

theorem origin (m : Mon) :
    Red O (ξ.value m) (if index m = 0 then 1 else 0) := by
  obtain ⟨a,b,c,d,e,g,h⟩ := m
  obtain ⟨hp,hq,hr,hs,hz,hg,hh⟩ := hs
  have he := ((((((hp.pow a).mul (hq.pow b)).mul (hr.pow c)).mul (hs.pow d)).mul (hz.pow e)).mul (hg.pow g)).mul (hh.pow h)
  split
  next ht =>
    simp only [index] at ht
    simpa only [Point.value,show a = 0 by omega,show b = 0 by omega,show c = 0 by omega,
      show d = 0 by omega,show e = 0 by omega,show g = 0 by omega,show h = 0 by omega,pow_zero,one_mul] using he
  next ht =>
    simp only [index] at ht
    have ha : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ g ≠ 0 ∨ h ≠ 0 := by omega
    rcases ha with ha|ha|ha|ha|ha|ha|ha <;> simpa only [Point.value,zero_pow ha,mul_zero,zero_mul] using he

theorem centre (t : Terms) : Red O (Seven.coeffs ξ t) (head t) := by
  induction t with
  | nil => simpa [head,Seven.coeffs] using Red.zero O
  | cons a l ih =>
    obtain ⟨m,i⟩ := a
    simpa [Seven.coeffs,head,mul_ite] using ((Red.nat O i).mul (origin hs m)).add ih

end Origin

def put (t : Terms) : Bin := ⟨codes t⟩

variable {fr : Bound O ξ d} {r : Bin}

theorem put_ok (fr : Bound O ξ d) (t : Terms) (ht : supported n t) :
    Holds fr n (put t) (Seven.coeffs ξ t) :=
  ⟨_,_,_,store_terms ξ t ht,centre fr.small _,centre fr.small _,
    by rw [sub_self,mul_zero]; exact Red.zero O⟩

def Valid (r : Bin) :=
  r.code.mass < radix ∧ ∀ m ∈ active, 7 ∣ digit r.code (index m)

instance (r : Bin) : Decidable (Valid r) := by unfold Valid; infer_instance

theorem read (hr : Holds fr 1 r a) (hv : Valid r) : Red O (d*a) 0 := by
  obtain ⟨b,_,_,⟨P,hf,hm,hb⟩,_,_,he⟩ := hr
  have ht := hb.truncate fr.drop
  have hp : Red O (d*total ξ P) 0 := by
    rw [total,Finset.mul_sum]
    apply DoubleMinus.red_sum_zero
    intro m h
    have h₀ := List.mem_toFinset.mp h
    have hd := hv.2 m h₀
    rw [Narrow.read_digit hf (hm.trans_lt hv.1) (inside (fit ((active_iff m).mp h₀)))] at hd
    obtain ⟨q,hq⟩ := hd
    rw [hq,Nat.cast_mul,Nat.cast_ofNat]
    convert (fr.seven.mul (Red.nat O q)).mul (origin fr.small m) using 1 <;> ring
  convert (he.add ht).add hp using 1 <;> ring

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
