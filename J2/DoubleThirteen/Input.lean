module

public import J2.ThreeNinetyEight.Table
public import J2.Octuple380.Source
public import J2.Path.Crossing

/-! # The primitive column of the two thirteenfold points -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Poles IntegralAxis Opposite

abbrev Input (P Q H : Plane K) (z : K) := Branch P Q H z 132 2 3 99 33 7 2 33 5 13

def mother (a w : K) := (X:K[X])^5*((X^2-C (a^2))^13*(X^2-C w))

variable [CharZero K] [IsAlgClosed K]

theorem positions (h : Input P Q H z) :
    ∃ a w : K, a ≠ 0 ∧ w ≠ 0 ∧ a^2 ≠ w ∧
      GD.unitLeading (col H) = mother a w ∧
      (GD.unitLeading (col H)).rootMultiplicity a = 13 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hl : L.natDegree = 14 := by
    have hp : ((Sieve.Edge.mk 99 33 7 2 33 5 13).corners 2 3).all
        (fun t => decide (t.2.sum = 14)) = true := by decide +kernel
    simpa only [masses_total] using of_decide_eq_true (List.all_eq_true.mp hp _ (h.corners ho hz))
  obtain ⟨g,hg,he⟩ := order_factor ho.monic.ne_zero (z^7)
  rw [hz] at hg
  have gn : g ≠ 0 := fun hh => he (by rw [hh,eval_zero])
  have hn := pow_ne_zero 13 (X_sub_C_ne_zero (z^7))
  have hm := ho.monic
  rw [Monic,hg,leadingCoeff_mul,((monic_X_sub_C _).pow _).leadingCoeff,one_mul] at hm
  change g.Monic at hm
  have hd : g.natDegree = 1 := by
    rw [hg,natDegree_mul hn gn,natDegree_pow,natDegree_X_sub_C] at hl
    omega
  let w := -g.coeff 0
  have hw : g = X-C w := by rw [show w = -g.coeff 0 from rfl,map_neg,sub_neg_eq_add,← hm.eq_X_add_C hd]
  have hw' : w ≠ 0 := by
    intro h₀
    apply ht.nz
    simp [hg,hw,h₀]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z^7) (by decide : 0 < 2)
  have han : a ≠ 0 := fun e => pow_ne_zero 7 h.root_ne (by simp [← ha,e])
  refine ⟨a,w,han,hw',?_,?_,by rw [ht.order han,ha,hz]⟩
  · rw [ha]
    simpa [hw,sub_ne_zero] using he
  rw [ht.split,hl,hg,hw,map_mul,map_pow,map_sub,map_sub,expand_C,expand_C,expand_X,mother,ha]

theorem descend (h : Input P Q H z) :
    ∃ U V J, Face 2 3 33 5 33 U V (GD.unitLeading (col H)) J ∧
      Bound (dir 1 1) U 66 ∧ Bound (dir 1 1) V 99 ∧ Grid U 1 2 66 ∧ Grid V 1 2 99 := by
  obtain ⟨a,b,J,_,_,hu⟩ := Cover.face_coordinates h
  obtain ⟨ht,hz⟩ := Cover.positive_zero h
  have hz' : (GD.unitLeading (col H)).rootMultiplicity 0 < 33 := by omega
  have hl := (Cover.level (u := 7) (v := 2) (D := 33) (B := 33) (γ := 9) rfl rfl h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,hv,h₁,h₂,hl,hh⟩ := IntegralAxis.lower (upper hu (by decide) ht hz' (by decide))
    (p := 2) (u := 7) (by decide)
    ⟨grid h.leading_left.bound (by decide) a,IntegralAxis.Arc.initial (Cover.original_bound h.leading_left.bound a)⟩
    ⟨grid h.leading_right.bound (by decide) b,IntegralAxis.Arc.initial (Cover.original_bound h.leading_right.bound b)⟩
    (by decide) hl
  refine ⟨U,V,J,⟨hu.left,hu.right,hu.coprime,hu.dp,hu.bound,hu.monic,hu.degree,hu.clock,hv.first,
    hv.second,hu.jn,?_⟩,?_,?_,h₁.grid,h₂.grid⟩
  · simpa only [mul_one,add_mul] using hv.equation
  · simpa [Level] using hl
  · simpa [Level] using hh

end J2.DoubleThirteen
