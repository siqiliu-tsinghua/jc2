module

public import J2.ThreeNinetyOne.Eleven.Columns

/-! # Specializing a scaled five-column system -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def factor (b : K) (i : ℕ) := if i < 3 then (1:K) else b

def Active (a b c d e : K) := a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0

theorem project_five [IsAlgClosed K] (O : ValuationSubring K)
    {a : K} (ha : Active a b c d e) :
    ∃ t A B C D E, Red O (t*a) A ∧ Red O (t*b) B ∧ Red O (t*c) C ∧
      Red O (t*d) D ∧ Red O (t*e) E ∧ Active A B C D E := by
  let u : Fin 5 → K := ![a,b,c,d,e]
  have hu : ∃ i, u i ≠ 0 := by
    rcases ha with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    exact ⟨4,h⟩
  obtain ⟨t,_,hm,i,hi⟩ := weighted O u (fun _ => 1) (fun _ => Nat.one_pos) hu
  simp only [pow_one] at hm hi
  let v (j : Fin 5) : O := ⟨u j*t,hm j⟩
  have hv (j : Fin 5) : Red O (t*u j) (residue O (v j)) := ⟨_,mul_comm _ _,rfl⟩
  have hn : residue O (v i) ≠ 0 := by
    have he : v i = 1 := Subtype.ext hi
    rw [he,map_one]
    exact one_ne_zero
  refine ⟨_,_,_,_,_,_,hv 0,hv 1,hv 2,hv 3,hv 4,?_⟩
  fin_cases i
  · exact .inl hn
  · exact .inr (.inl hn)
  · exact .inr (.inr (.inl hn))
  · exact .inr (.inr (.inr (.inl hn)))
  exact .inr (.inr (.inr (.inr hn)))

def system (n : ℕ) (Y : ℕ → ℕ → K) (Z : ℕ → K) : Prop :=
  ∃ a b c d e : K, Active a b c d e ∧ ∀ i < n,
    Y i 0*a+Y i 1*b+Y i 2*c+Y i 3*d+Z i*e = 0

theorem specialize [CharZero K] [IsAlgClosed K] {u v z : K} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z) (y : Chart O f g p q)
    (hn : n ≤ 10) (hd : d ≠ 0) (he : e ≠ 0)
    {Y : ℕ → ℕ → ResidueField O} {T : ℕ → ResidueField O}
    (hy : ∀ i < n, ∀ j < 4, Red O (factor d i*factor d j*front h i j) (Y i j))
    (ht : ∀ i < n, Red O (factor d i*e*lastColumn h i) (T i)) :
    system n Y T := by
  obtain ⟨a,b,c,r,s,ha,hs⟩ := row_kernel x y
  have ha' : Active a b c (d⁻¹*r) (e⁻¹*s) := by
    simpa only [Active,ne_eq,mul_eq_zero,inv_eq_zero,hd,he,false_or] using ha
  obtain ⟨t,A,B,C,D,E,hA,hB,hC,hD,hE,hv⟩ := project_five O ha'
  refine ⟨A,B,C,D,E,hv,?_⟩
  intro i hi
  have hY := hy i hi
  have hh := (((((hY 0 (by decide)).mul hA).add ((hY 1 (by decide)).mul hB)).add
    ((hY 2 (by decide)).mul hC)).add ((hY 3 (by decide)).mul hD)).add ((ht i hi).mul hE)
  apply hh.of_eq_zero
  have hv := hs i (by omega)
  rw [row] at hv
  rw [show factor d 0 = 1 from rfl,show factor d 1 = 1 from rfl,
    show factor d 2 = 1 from rfl,show factor d 3 = d from rfl]
  field_simp
  linear_combination factor d i*t*hv

end DoublePlus

end J2.ThreeNinetyOne.Eleven
