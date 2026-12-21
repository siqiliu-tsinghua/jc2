module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualInitial

/-! # The cube constraints at the common scale of an actual pair -/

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

variable {δ : K}

theorem translated_coeff (hf : f.natDegree ≤ 22) (he : Agree 49 (h^4) f) (k : ℕ) :
    translate h.coeff k = (Fold.shift f).coeff k := by
  rw [translate,acc_sum,Fold.shift]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (n:=23) (by omega),sum_comp,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  dsimp only
  rw [pow4_eq,he.coeff (by omega),mul_comp,pow_comp,C_comp,X_comp,coeff_C_mul,
    show (X-1:K[X]) = X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow,
    neg_one_pow_eq_ite,Nat.cast_zero]
  simp only [Nat.even_iff]
  split <;> ring

structure Stage (O : ValuationSubring K) (h : K[X]) (v z : K) (ξ : Point K) (δ : K)
    (S T A B : ResidueField O) (F : Polynomial (ResidueField O)) : Prop where
  src : Source O h v z ξ
  nz : δ ≠ 0
  small : Red O δ⁻¹ 0
  seven : Red O (δ^14*7) 0
  first : First O ξ (δ^2) S T A B 0
  six : Red O (δ^2*h.coeff 6) (T+5*A+3*B)
  coeff : ∀ i < 4, Red O (δ^(4-i)*translate h.coeff (9+i)) (F.coeff (9+i))
  degree : F.natDegree ≤ 13
  monic : F.coeff 13 = 1
  cube : ∀ i, 26 ≤ i → i < 35 → (F^3).coeff i = 0
  at25 : (F^3).coeff 25 = S^7
  active : S = 0 → T = 0 → A = 0 → B = 0 → F = X^13 → False

set_option maxRecDepth 12000 in
theorem initial_six : regular (root 6) ∧ head (root 6) = 0 ∧
    mark 0 (root 6) = 0 ∧ mark 1 (root 6) = 1 ∧ mark 2 (root 6) = 5 ∧ mark 3 (root 6) = 3 := by
  decide +kernel

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem adjust (y : Setup O f g h u v z c e U V Z) :
    ∃ ξ δ S T A B F, Stage O h (v/u) (z/u^2) ξ δ S T A B F := by
  obtain ⟨r,δ,D,F,H,fr⟩ := Fold.choose y
  have src := source y
  obtain ⟨S,T,A,B,sc,he⟩ := start fr src
  subst H
  obtain ⟨hd,hc,h25⟩ := Fold.order y fr.agree fr.root fr.nz fr.small fr.seven fr.diff fr.poly
  subst D
  refine ⟨_,_,_,_,_,_,_,src,fr.nz,fr.small,fr.seven,sc,?_,?_,fr.bound,fr.monic,hc,h25,?_⟩
  · have pr := sc.precision src.small (Fold.lower fr.nz fr.small fr.seven (by decide : 2 < 14))
      (lower_sixth fr (by decide))
    obtain ⟨hr,h₀,hs,ht,ha,hb⟩ := initial_six
    have hx := sc.read src.small hr
    simp only [linearPart,h₀,hs,ht,ha,hb,Int.cast_zero,Int.cast_one,Int.cast_ofNat,zero_mul,
      one_mul,zero_add,mul_zero,add_zero,sub_zero] at hx
    convert (src.gap pr (by decide : 6 < 49)).add hx using 1
    · unfold ref
      ring
    rw [zero_add]
  · intro i hi
    have ht := fr.poly.coeff (9+i)
    rwa [Fold.normalized_coeff fr.nz _ (by omega),show 13-(9+i) = 4-i by omega,
      ← translated_coeff y.df y.fourth] at ht
  intro hs ht ha hb hf
  have hn := fr.active
  simp [Fold.ray,hs,ht,ha,hb,hf] at hn

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
