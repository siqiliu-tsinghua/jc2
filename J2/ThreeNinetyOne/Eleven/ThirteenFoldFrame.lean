module

public import J2.ThreeNinetyOne.Eleven.ThirteenCubic
import J2.Good.Primitive

/-! # Simultaneous scaling for the cube and the root variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Fold
local notation "L" => Good.linear
variable {δ : K} {S T Q : ResidueField O}

/-- One scale controls the translated coefficients, the entire truncated
root, and the absolute size of seven. -/
structure Frame (O : ValuationSubring K) (f h r : K[X]) (δ : K)
    (D : ResidueField O) (F H : Polynomial (ResidueField O)) : Prop where
  agree : Agree 49 h r
  root : RedPoly O r (L 1^40)
  degree : r.natDegree ≤ 48
  nz : δ ≠ 0
  small : Red O δ⁻¹ 0
  seven : Red O (δ^14*7) D
  diff : RedPoly O (C (δ^2)*(r-L 1^40)) H
  poly : RedPoly O (normalized δ f) F
  bound : F.natDegree ≤ 13
  monic : F.coeff 13 = 1
  active : D ≠ 0 ∨ H ≠ 0 ∨ F ≠ X^13

theorem upper (hf : RedPoly O f (L 1^13)) (hn : δ ≠ 0) (hs : Red O δ⁻¹ 0)
    (hi : 13 < i) : Red O ((normalized δ f).coeff i) 0 := by
  have ht := ((shifted hf).coeff i).mul (hs.pow (i-13))
  rw [zero_pow (by omega : i-13 ≠ 0),mul_zero] at ht
  rw [normalized,coeff_C_mul,coeff_dilate]
  have he : δ^13*(δ⁻¹)^i = (δ⁻¹)^(i-13) := by
    rw [show i = 13+(i-13) by omega,pow_add,← mul_assoc,inv_pow δ 13,
      mul_inv_cancel₀ (pow_ne_zero 13 hn),one_mul,Nat.add_sub_cancel_left]
  rwa [mul_left_comm,he]

theorem normalize (hf : RedPoly O f (L 1^13)) (hn : δ ≠ 0) (hs : Red O δ⁻¹ 0)
    (hsml : ∀ i, i < 13 → δ^(13-i)*(shift f).coeff i ∈ O) :
    ∃ F, RedPoly O (normalized δ f) F ∧ F.natDegree ≤ 13 ∧ F.coeff 13 = 1 := by
  have hc : Red O ((normalized δ f).coeff 13) 1 := by
    rw [normalized_coeff hn _ le_rfl,Nat.sub_self,pow_zero,one_mul]
    simpa only [shift_pow,shift_line,coeff_X_pow_self] using (shifted hf).coeff 13
  obtain ⟨F,hF⟩ := RedPoly.of_integral (A:=O) (f:=normalized δ f) (by
    intro i
    rcases lt_trichotomy i 13 with hi|rfl|hi
    · rw [normalized_coeff hn _ hi.le]
      exact hsml i hi
    · exact hc.mem
    exact (upper hf hn hs hi).mem)
  exact ⟨F,hF,natDegree_le_iff_coeff_eq_zero.mpr fun _ hi =>
    (hF.coeff _).unique (upper hf hn hs hi), (hF.coeff 13).unique hc⟩

abbrev Index := Option (Option (Fin 13))

def input (f r : K[X]) : Index → K[X]
  | none => C 7
  | some none => r-L 1^40
  | some (some i) => C ((shift f).coeff i)

def weight : Index → ℕ
  | none => 14
  | some none => 2
  | some (some i) => 13-i

variable [CharP (ResidueField O) 7]

theorem small (hf : RedPoly O f (L 1^13)) (hr : RedPoly O r (L 1^40)) (i : Index) :
    RedPoly O (input f r i) 0 := by
  rcases i with _|(_|i)
  · simpa only [input,map_ofNat] using seven O
  · simpa only [input,sub_self] using hr.sub ((DoubleMinus.red_line (Red.one O)).pow 40)
  have hh := (shifted hf).coeff i
  rw [shift_pow,shift_line,coeff_X_pow,ite_eq_right (ne_of_lt i.isLt)] at hh
  simpa only [input,map_zero] using hh.const

theorem choose [CharZero K] [IsAlgClosed K] (y : Setup O f g h u v z c e U V Z) :
    ∃ r δ D F H, Frame O f h r δ D F H := by
  obtain ⟨r,ha,hr,dr⟩ := root y
  have hf := (source y).1
  have hp : ∀ i, 0 < weight i := by
    rintro (_|(_|i))
    · decide
    · decide
    exact Nat.sub_pos_of_lt i.isLt
  have hx : input f r none ≠ 0 := by simp [input]
  obtain ⟨δ,Φ,hn,hm,i,hi⟩ := weighted_family O (input f r) weight hp ⟨none,hx⟩
  have hs : δ ∉ O := by
    intro ht
    obtain ⟨A,hA⟩ := Red.exists_of_mem ht
    have he := ((hA.pow (weight i)).const.mul (small hf hr i))
    rw [mul_zero] at he
    exact hi ((hm i).eq he rfl)
  have hδ := Red.reciprocal hs
  have hd : RedPoly O (C (δ^14*7)) (Φ none) := by rw [map_mul]; exact hm none
  obtain ⟨h₇,hD⟩ := hd.of_const
  have he (j : Fin 13) :
      RedPoly O (C (δ^(13-j.val)*(shift f).coeff j)) (Φ (some (some j))) := by
    rw [map_mul]
    exact hm (some (some j))
  obtain ⟨F,hF,hf',h₁⟩ := normalize hf hn hδ (fun j hj => (he ⟨j,hj⟩).of_const.1.mem)
  refine ⟨r,δ,_,F,_,ha,hr,dr,hn,hδ,h₇,hm (some none),hF,hf',h₁,?_⟩
  rcases i with _|(_|i)
  · exact .inl fun he => hi (hD.trans (by rw [he,map_zero]))
  · exact .inr (.inl hi)
  refine .inr (.inr fun h => hi ?_)
  have hc := hF.coeff i
  rw [h,coeff_X_pow,ite_eq_right (ne_of_lt i.isLt),normalized_coeff hn _ i.isLt.le] at hc
  rw [(he i).of_const.2,(he i).of_const.1.unique hc,map_zero]

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
