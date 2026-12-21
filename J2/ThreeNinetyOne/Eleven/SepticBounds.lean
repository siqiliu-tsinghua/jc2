module

public import J2.ThreeNinetyOne.Eleven.SepticSeriesInput

/-! # Valuation bounds for all omitted monomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Series
variable {ξ : Point K} {x : ℕ → ResidueField O} {Y : ResidueField O}

structure Control (O : ValuationSubring K) (ξ : Point K) (Y : ResidueField O) : Prop where
  small : Red O ξ.p 0
  pn : ξ.p ≠ 0
  ratio : Red O (7/ξ.p^14) 3
  mid : Red O (ξ.q/ξ.p^7) Y
  corr : Red O (ξ.r/ξ.p^19) 0
  vel : Red O (ξ.s/ξ.p) 0
  gap : Red O (ξ.z/ξ.p^2) 0

structure Bounds (O : ValuationSubring K) (ξ : Point K) (d : K)
    (x : ℕ → ResidueField O) : Prop where
  top : Red O (d*(7*ξ.p^7)) (x 0)
  vel : Red O (d*(ξ.p^2*ξ.s)) (x 2)
  gap : Red O (d*(ξ.p*ξ.z)) (x 3)
  corr : Red O (d*(ξ.p*ξ.r)) (x 4)
  mid : Red O (d*(7*ξ.q)) (x 6)

namespace Control
variable (y : Control O ξ Y)
include y

theorem small_all : Red O ξ.p 0 ∧ Red O ξ.q 0 ∧ Red O ξ.r 0 ∧ Red O ξ.s 0 ∧ Red O ξ.z 0 := by
  refine ⟨y.small,?_,?_,?_,?_⟩
  · simpa [mul_div_cancel₀ _ (pow_ne_zero 7 y.pn)] using (y.small.pow 7).mul y.mid
  · simpa [mul_div_cancel₀ _ (pow_ne_zero 19 y.pn)] using (y.small.pow 19).mul y.corr
  · simpa [mul_div_cancel₀ _ y.pn] using y.small.mul y.vel
  simpa [mul_div_cancel₀ _ (pow_ne_zero 2 y.pn)] using (y.small.pow 2).mul y.gap

theorem scaled (m : Mon) (hn : i ≤ weight m)
    (ht : i < weight m ∨ 0 < m.2.2.1 ∨ 0 < m.2.2.2.1 ∨ 0 < m.2.2.2.2) :
    Red O (ξ.value m/ξ.p^i) 0 := by
  obtain ⟨a,b,c,d,e⟩ := m
  let n := weight (a,b,c,d,e)
  have hr := ((((y.small.pow (n-i)).mul (y.mid.pow b)).mul
    (y.corr.pow c)).mul (y.vel.pow d)).mul (y.gap.pow e)
  have he : ξ.value (a,b,c,d,e)/ξ.p^i =
      ξ.p^(n-i)*(ξ.q/ξ.p^7)^b*(ξ.r/ξ.p^19)^c*(ξ.s/ξ.p)^d*(ξ.z/ξ.p^2)^e := by
    have hm : ξ.p^(n-i) = ξ.p^n/ξ.p^i := by
      rw [eq_div_iff (pow_ne_zero _ y.pn),← pow_add,Nat.sub_add_cancel hn]
    rw [hm]
    simp only [Point.value,n,weight,pow_add,pow_mul,div_pow]
    field_simp [y.pn]
  rw [he]
  rcases ht with ht|ht|ht|ht
  · simpa only [zero_pow (by omega : n-i ≠ 0),zero_mul] using hr
  · simpa only [zero_pow (show c ≠ 0 from ht.ne'),mul_zero,zero_mul] using hr
  · simpa only [zero_pow (show d ≠ 0 from ht.ne'),mul_zero,zero_mul] using hr
  simpa only [zero_pow (show e ≠ 0 from ht.ne'),mul_zero] using hr

theorem multiple (h : Bounds O ξ d x) : Red O (d*49) 0 := by
  have hr := (h.top.mul y.ratio).mul (y.small.pow 7)
  rw [zero_pow (by decide : 7 ≠ 0),mul_zero] at hr
  convert hr using 1
  field_simp [y.pn]
  ring

theorem tail [CharP (ResidueField O) 7] [CharZero K] (h : Bounds O ξ d x) (m : Mon) (hm : m ∉ slots) : Red O (d*ξ.value m) 0 := by
  obtain ⟨a,b,c,l,t⟩ := m
  simp only [slots,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_cons,
    Prod.mk.injEq,List.not_mem_nil,or_false] at hm
  have hr (u : Mon) {k : ℕ} (hk : k ≤ weight u)
      (ht : k < weight u ∨ 0 < u.2.2.1 ∨ 0 < u.2.2.2.1 ∨ 0 < u.2.2.2.2)
      {v : K} {V : ResidueField O} (hv : Red O (d*(ξ.p^k*v)) V) : Red O (d*(v*ξ.value u)) 0 := by
    have he := hv.mul (y.scaled u hk ht)
    rw [mul_zero] at he
    convert he using 1
    field_simp [y.pn]
  cases l with
  | succ l =>
    have ht := hr (a,b,c,l,t) (k:=2) (by simp only [weight]; omega)
      (by simp only [weight]; omega) h.vel
    convert ht using 1
    simp only [Point.value,pow_succ]
    ring
  | zero =>
    cases t with
    | succ t =>
      have ht := hr (a,b,c,0,t) (k:=1) (by simp only [weight]; omega)
        (by simp only [weight]; omega) (v:=ξ.z) (by rw [pow_one]; exact h.gap)
      convert ht using 1
      simp only [Point.value,pow_succ]
      ring
    | zero =>
      cases c with
      | succ c =>
        have ht := hr (a,b,c,0,0) (k:=1) (by simp only [weight]; omega)
          (by simp only [weight]; omega) (v:=ξ.r) (by rw [pow_one]; exact h.corr)
        convert ht using 1
        simp only [Point.value,pow_succ]
        ring
      | zero =>
        have h₂ : 21 < weight (a,b,0,0,0) := by
          by_contra! hl
          apply hm
          simp only [weight] at hl
          exact Or.inl ⟨b,by omega,a,by omega,rfl,rfl,rfl,rfl,rfl⟩
        have h₃ : (3:ResidueField O) ≠ 0 := by
          intro he
          have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
          exact one_ne_zero (α:=ResidueField O) (by linear_combination h₇-2*he)
        have ht := (h.top.mul (y.ratio.inv h₃)).mul (y.scaled _ h₂.le (Or.inl h₂))
        rw [mul_zero] at ht
        convert ht using 1
        field_simp [y.pn]

end Control

end Series

end Septic

end J2.ThreeNinetyOne.Eleven
