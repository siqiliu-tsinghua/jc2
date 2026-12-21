module

public import J2.ThreeNinetyOne.Eleven.ShortNarrow

/-! # A sharp fifth-order bound and the three initial equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

variable {y : ℕ → ResidueField O} {T : ResidueField O}

abbrev Fifth (O : ValuationSubring K) (r : K[X]) (c ε : K) (x y : ℕ → ResidueField O) :=
  Common O r c ε (ε^5) x y 1

variable [CharZero K] [CharP (ResidueField O) 7]
  (st : Stage O f g h r t l w v z c e δ P Q H D)
  (sc : Zoom O δ v z ε B V Z)
include st sc

theorem Stage.fifth [IsAlgClosed K] : ∃ x y, Fifth O r c ε x y := by
  obtain ⟨d,x,y,T,s,hn⟩ := common O r c sc.nz
  have hu : T ≠ 0 := by
    intro ht
    have he := s.fifth_eq st sc
    rw [ht,zero_mul] at he
    obtain ⟨hx,hy⟩ := (s.narrow st sc).empty he
    exact hn ht hx hy
  have hh : d ≠ 0 := left_ne_zero_of_mul (s.fifth.ne hu)
  have he := sc.nz
  refine ⟨fun i => T⁻¹*x i,fun i => T⁻¹*y i,?_,⟨?_⟩,⟨?_⟩⟩
  · simpa [inv_pow,mul_inv_cancel₀ (pow_ne_zero 5 he)] using Red.one O
  · intro i hi
    convert (s.fifth.inv hu).mul (s.first.scaled _ hi) using 1
    rw [inv_pow]
    field_simp
  intro i hi
  convert (s.fifth.inv hu).mul (s.second.scaled _ hi) using 1
  rw [inv_pow]
  field_simp

variable (s : Fifth O r c ε x y)
include s

theorem Fifth.low (hi : i < 3) : low2 (Good.dilate B H).coeff 1 V Z (2+i) = 0 := by
  have hh := Graded.root (n:=6) (sc.root st.frame.nz st.roots.large)
  have hv : Weight O ε 1 v V := by simpa [Weight] using sc.vel
  have ht := (hh.second (by decide) hv sc.gap (2+i) (by omega)).red
  have hx := s.entry st sc (by omega : i < 5)
  rw [s.repeat_eq st sc hi] at hx
  have hm := hx.mul (sc.small.pow (5-(2+i)))
  rw [zero_mul] at hm
  have hn := sc.nz
  apply (mul_eq_zero.mp _).resolve_left (char_ne 6 (by decide))
  apply ((Red.nat O 6).mul ht).eq hm
  rw [inv_pow,show ε^5=ε^(2+i)*ε^(5-(2+i)) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  push_cast
  field_simp

theorem Fifth.terminal (hl : low2 (Good.dilate B H).coeff 1 V Z 5 = 0) :
    (∀ i < 7, x i = 0) ∧ (∀ i < 7, y i = 0) := by
  apply (s.narrow st sc).empty
  rw [s.fifth_eq st sc,hl,mul_zero,mul_zero]

end Short

end J2.ThreeNinetyOne.Eleven
