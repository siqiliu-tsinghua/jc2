module

public import J2.ThreeNinetyOne.Eleven.SingleRows

/-! # Three possible residual directions for each simple factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
local notation "L" => Good.linear

structure Normal (O : ValuationSubring K) (plain : Bool) (h : K[X]) (u v z : K) : Prop where
  unit : h.coeff 0 = 1
  first : h.coeff 1 = 1
  reduction : Match (Red O) 49 h.coeff (model (ResidueField O) plain)
  rows : ∀ i < 65, equations h.coeff u v z i = 0

def Small (O : ValuationSubring K) (plain same : Bool) :=
  ∃ h u z, Normal O plain h u 1 z ∧ Red O u (if same then 1 else 0) ∧ Red O z 0

def Quadratic (O : ValuationSubring K) (plain : Bool) :=
  ∃ h v z Z, Normal O plain h 1 v z ∧ Red O v 0 ∧ Red O z Z ∧ 3+Z-Z^2 = 0

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7] {plain : Bool}

theorem split_directions (x : Lifted O f g h u v z F G H U V Z)
    (he : h.coeff 1 = 1) (hh : Match (Red O) 49 h.coeff (model (ResidueField O) plain)) :
    Small O plain false ∨ Small O plain true ∨ Quadratic O plain := by
  rcases directions x hh with ⟨hn,hz,hu⟩|⟨hn,hv,hz⟩
  · have hx := speed x (x.rv.inv hn) (inv_ne_zero hn)
    rw [inv_mul_cancel₀ (x.rv.ne hn),inv_mul_cancel₀ hn,hz,mul_zero] at hx
    have hr : Normal O plain h (v⁻¹*u) 1 (v⁻¹^2*z) :=
      ⟨hx.unit,he,hh,fun _ hi => vanish hx hi⟩
    rcases hu with hu|hu
    · exact .inl ⟨_,_,_,hr,by simpa only [hu,mul_zero,Bool.false_eq_true,↓reduceIte] using hx.ru,
        hx.rz⟩
    exact .inr (.inl ⟨_,_,_,hr,by simpa only [hu,inv_mul_cancel₀ hn,↓reduceIte] using hx.ru,
      hx.rz⟩)
  have hx := speed x (x.ru.inv hn) (inv_ne_zero hn)
  rw [inv_mul_cancel₀ (x.ru.ne hn),inv_mul_cancel₀ hn,hv,mul_zero] at hx
  refine .inr (.inr ⟨_,_,_,_,⟨hx.unit,he,hh,fun _ hi => vanish hx hi⟩,hx.rv,hx.rz,?_⟩)
  field_simp
  linear_combination hz

def shape (K : Type*) [Field K] (plain : Bool) :=
  if plain then (L (1:K))^11 else L 1^7*L (-2:K)^4

theorem branches (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = shape (ResidueField O) plain) :
    Small O plain false ∨ Small O plain true ∨ Quadratic O plain := by
  let B : ResidueField O := if plain then 1 else -2
  have hi : B*(slope plain : ResidueField O) = 1 := by
    have hp : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    cases plain <;> norm_num [B,slope]
    linear_combination -hp
  have hg : F = L 1^7*L B^4 := by
    rw [hf]
    cases plain <;> simp [shape,B,← pow_add]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,he,hh⟩ := normalize x hg hi
  exact split_directions hx he hh

end Single

end J2.ThreeNinetyOne.Eleven
