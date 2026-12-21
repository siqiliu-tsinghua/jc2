module

public import J2.ThreeNinetyOne.Eleven.ShortInner

/-! # The first ten upper coefficients have no inner contribution -/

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

namespace Inner

theorem pair (fr : Frame O f g δ P Q D) (hn : D ≠ 0) (ha : Red O (d*7) A)
    (ht : RedPoly O (Good.dilate δ w) H) (hw : RedPoly O w 1) (hi : 21 < i) (hu : i < 49)
    (j : ℕ) : ∃ B, Red O (d*(response (shell K*w) j).coeff i) B ∧
      Red O (d*(response (shell K) j).coeff i) B := by
  obtain ⟨r,F,hf,he⟩ := shell_response ha j
  obtain ⟨t,G,hg,hb⟩ := power ha
  have hr := he.mul (Agree.refl (w^7))
  have hs := hb.mul (Agree.refl (w^6*GD.radial w))
  have hv := ((hf.mul (hw.pow 7)).add (hg.mul ((hw.pow 6).mul
    ((RedPoly.var O).mul hw.deriv)))).coeff i
  rw [one_pow,one_pow,derivative_one,mul_zero,one_mul,mul_one,mul_zero,add_zero] at hv
  refine ⟨F.coeff i,?_,?_⟩
  · have hh := hv.add (pure fr hn ha ht hi j)
    rw [add_zero,coeff_add,← hr.coeff hu,← GD.radial,← hs.coeff hu,mul_assoc (C d),
      mul_assoc (C d) (_-1),
      coeff_C_mul,coeff_C_mul,← mul_add,← mul_add] at hh
    rwa [product,coeff_add,coeff_add]
  rw [← coeff_C_mul,he.coeff hu]
  exact hf.coeff _

theorem sum_zero {s : ℕ → K} (hs : ∀ j < n, Red O (s j) 0) :
    Red O (∑ j ∈ Finset.range n, s j) 0 := by
  induction n with
  | zero => simpa using Red.zero O
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simpa using (ih (fun j hj => hs j (by omega))).add (hs n (by omega))

theorem high (fr : Frame O f g δ P Q D) (hn : D ≠ 0) (ha : Red O (d*7) A)
    (ht : RedPoly O (Good.dilate δ w) H) (hu : w.coeff 0 = 1) (hi : i < 10) :
    Red O (d*(high2 (shell K*w).coeff i-high2 (shell K).coeff i)) 0 := by
  have hw := outer_unit fr ht hu
  have h₁ := (shell_red O).mul hw
  rw [mul_one] at h₁
  rw [high2_eq,high2_eq,lastColumn,lastColumn,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply sum_zero
  intro j hj
  obtain ⟨B,hm,hl⟩ := pair fr hn ha ht hw (i:=39+(i-j)) (by omega) (by omega) j
  have hz := ((h₁.coeff j).mul hm).sub (((shell_red O).coeff j).mul hl)
  rw [sub_self,above,above] at hz
  convert hz using 1
  ring

end Inner

theorem Roots.high [CharP (ResidueField O) 7] (ht : Roots O h r t l w δ P H)
    (b : Edge.Bound O r d x) (fr : Frame O f g δ P Q D) (hs : Split O f r t)
    (hn : D ≠ 0) (hi : i < 10) :
    Red O (d*high2 h.coeff i) (Edge.value x Edge.y₂ i) := by
  have hu := ((ht.aligned b fr hs).high_2 hi).recover
    ((Edge.rows hs b ht.l0 ht.left).up₂ i hi)
    (Inner.high fr hn b.frame.seven ht.large ht.w0 hi)
  rwa [add_zero] at hu

end Short

end J2.ThreeNinetyOne.Eleven
