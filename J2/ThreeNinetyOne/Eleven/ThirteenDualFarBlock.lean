module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualFarSlopes

/-! # The second pole order and the four terms of smaller order -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

variable {ε : K} {R : ResidueField O}


variable {η : Point (ResidueField O)}

namespace Far

def block (ξ : Point K) (p e : K) : ℕ → K
  | 0 => ξ.b
  | 1 => ξ.s^2
  | _ => (p*e)⁻¹

structure Block (O : ValuationSubring K) (ξ : Point K) (p e d : K) (U V D : ResidueField O) : Prop where
  b : Red O (d*ξ.b) U
  s : Red O (d*ξ.s^2) V
  r : Red O (d*(p*e)⁻¹) D
  active : U = 0 → V = 0 → D = 0 → False

theorem Frame.select_block [IsAlgClosed K] (fr : Frame O h v z ξ δ p e S T A B F η R) :
    ∃ d U V D, Block O ξ p e d U V D := by
  have hw : ∀ i < 3, Red O (block ξ p e i) 0 := by
    intro i hi
    interval_cases i
    · exact fr.st.src.small.2.2.2.1
    · simpa [block] using fr.st.src.small.1.pow 2
    simpa [block,mul_comm] using fr.big.small.mul fr.small
  obtain ⟨d,x,-,-,hx,i,hi,hn⟩ :=
    choose _ hw ⟨2,by decide,inv_ne_zero (mul_ne_zero fr.big.nz fr.nz)⟩
  exact ⟨d,x 0,x 1,x 2,hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),
    fun a b c => hn (by interval_cases i <;> assumption)⟩

namespace Block

def bi : Mon := (0,0,0,1,0,1,0)
def bb : Mon := (0,0,0,2,0,0,0)
def bc : Mon := (0,0,0,1,1,0,0)
def ssi : Mon := (2,0,0,0,0,1,0)

def check (τ : Terms) :=
  ∀ p ∈ τ, p.1 = bi ∨ p.1 = bb ∨ p.1 = bc ∨ p.1 = ssi ∨ valid 2 p.1

instance (τ) : Decidable (check τ) := by unfold check; infer_instance

def select (m : Mon) := decide (m = bi ∨ m = ssi) || keep 2 m

def value (η : Point K) (u v d : K) (m : Mon) :=
  if m = bi then u*η.j else if m = ssi then v*η.j else d*lead η m

theorem special :
    select bi = true ∧ select ssi = true ∧ select bb = false ∧ select bc = false ∧
    bi ≠ ssi ∧ ssi ≠ bi := by decide

variable (fr : Frame O h v z ξ δ p e S T A B F η R) (bl : Block O ξ p e d U V D)
include fr bl

theorem read (hh : check (rhs i)) :
    Red O (d*p*out ξ i) (sumTerms (value η U V D) (crop select (rhs i))) := by
  obtain ⟨h₀,h₁,h₂,h₃,_,hn⟩ := special
  apply limit_crop
  intro a ha
  obtain ⟨m,x⟩ := a
  have hm := hh (m,x) ha
  dsimp only at hm ⊢
  by_cases hi : m = bi
  · subst m
    rw [ite_eq_left h₀,value,ite_eq_left rfl]
    convert bl.b.mul fr.big.i using 1
    simp only [Point.value,bi,pow_one,pow_zero]
    ring
  by_cases hs : m = ssi
  · subst m
    rw [ite_eq_left h₁,value,ite_eq_right hn,ite_eq_left rfl]
    convert bl.s.mul fr.big.i using 1
    simp only [Point.value,ssi,pow_one,pow_zero]
    ring
  rcases hm with h|rfl|rfl|h|h
  · contradiction
  · rw [h₂,ite_eq_right (by decide)]
    convert bl.b.mul (fr.first_zero fr.st.first.b) using 1
    · simp only [Point.value,bb,pow_zero]
      ring
    ring
  · rw [h₃,ite_eq_right (by decide)]
    convert bl.b.mul (fr.first_zero fr.st.first.c) using 1
    · simp only [Point.value,bc,pow_one,pow_zero]
      ring
    ring
  · contradiction
  have ht := bl.r.mul (fr.term h)
  convert ht using 1
  · have hp := fr.big.nz
    have he := fr.nz
    field_simp
  simp [select,hi,hs,value,mul_ite]

theorem response [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7] (hi : i < 10)
    (hh : check (rhs (42+i))) :
    sumTerms (value η U V D) (crop select (rhs (42+i))) = 0 := by
  apply (bl.read fr hh).unique
  apply fr.st.src.response _ hi
  apply shrink (fr.precision (n:=2) (by decide) (fun _ => fr.slopes.2.1)) bl.r
  have hp := fr.big.nz
  have he := fr.nz
  field_simp

end Block

end Far

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
