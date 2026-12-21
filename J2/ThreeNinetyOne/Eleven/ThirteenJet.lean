module

public import J2.ThreeNinetyOne.Eleven.ThirteenInitial
public import J2.ThreeNinetyOne.Eleven.SepticSeriesLayer

/-! # Five variables through weighted order seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single Check.Box
namespace Jet

/-- The two variables of weight one come first. -/
abbrev Mon := ℕ × ℕ × ℕ × ℕ × ℕ

def weight (m : Mon) :=
  m.1+m.2.1+2*m.2.2.1+2*m.2.2.2.1+2*m.2.2.2.2

def index (m : Mon) :=
  140*m.1+141*m.2.1+310*m.2.2.1+316*m.2.2.2.1+326*m.2.2.2.2

def layout : Wide.Layout := ⟨(1,1,1),1120⟩

def slots : List Mon :=
  (List.range 4).flatMap fun c =>
  (List.range (4-c)).flatMap fun b =>
  (List.range (4-c-b)).flatMap fun a =>
  (List.range (8-2*c-2*b-2*a)).flatMap fun t =>
  (List.range (8-2*c-2*b-2*a-t)).map fun s => (s,t,a,b,c)

theorem member (m : Mon) : m ∈ slots ↔ weight m ≤ 7 := by
  obtain ⟨s,t,a,b,c⟩ := m
  simp [slots,weight]
  omega

theorem inside {m : Mon} (hm : m ∈ slots) : index m < 1120 := by
  rw [member] at hm
  unfold weight at hm
  unfold index
  omega

set_option maxRecDepth 6000 in
theorem unique : (slots.map index).Nodup := by decide +kernel

theorem separate {m n : Mon} (hm : m ∈ slots) (h : index m = index n) : m = n := by
  have ht := inside hm
  rw [h] at ht
  have hn : n ∈ slots := by
    rw [member]
    unfold index at ht
    unfold weight
    omega
  exact List.inj_on_of_nodup_map unique hm hn h

structure Point (K : Type*) where
  s : K
  t : K
  a : K
  b : K
  c : K

def Point.value (ξ : Point K) (m : Mon) :=
  ξ.s^m.1*ξ.t^m.2.1*ξ.a^m.2.2.1*ξ.b^m.2.2.2.1*ξ.c^m.2.2.2.2

variable {ξ : Point K} {P Q : Polynomial ℕ}

inductive Rep (ξ : Point K) : Polynomial ℕ → K → Prop
  | atom (m : Mon) (a : ℕ) : Rep ξ (monomial (index m) a) (a*ξ.value m)
  | plus {f g : Polynomial ℕ} {u v : K} : Rep ξ f u → Rep ξ g v → Rep ξ (f+g) (u+v)

theorem Rep.left (h : Rep ξ Q b) (m : Mon) (i : ℕ) :
    Rep ξ (monomial (index m) i * Q) (i*ξ.value m*b) := by
  induction h with
  | atom n j =>
    have he : index m + index n = index (m+n) := by
      simp only [index,Prod.fst_add,Prod.snd_add]
      ring
    have hv : ξ.value m*ξ.value n = ξ.value (m+n) := by
      simp only [Point.value,Prod.fst_add,Prod.snd_add,pow_add]
      ring
    rw [monomial_mul_monomial,he,mul_mul_mul_comm,hv,← Nat.cast_mul]
    exact .atom _ _
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem Rep.mul (h : Rep ξ P a) (hg : Rep ξ Q b) : Rep ξ (P*Q) (a*b) := by
  induction h with
  | atom m i => exact hg.left m i
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

def gather (ξ : Point K) (P : Polynomial ℕ) :=
  ∑ m ∈ slots.toFinset, (P.coeff (index m) : K)*ξ.value m

theorem Rep.gathered (h : Rep ξ P a)
    (hw : ∀ m ∉ slots, Red O (d*ξ.value m) 0) :
    Red O (d*(a-gather ξ P)) 0 := by
  induction h with
  | atom m i =>
    by_cases hm : m ∈ slots
    · rw [gather,Finset.sum_eq_single_of_mem _ (List.mem_toFinset.mpr hm),
        coeff_monomial_same,sub_self,mul_zero]
      · exact Red.zero O
      intro n hn hne
      rw [coeff_monomial,ite_eq_right (fun (h : index m = index n) => hne (separate (List.mem_toFinset.mp hn) h.symm)),
        Nat.cast_zero,zero_mul]
    rw [gather,Finset.sum_eq_zero,sub_zero,mul_left_comm]
    · simpa only [mul_zero] using (Red.nat O i).mul (hw m hm)
    intro n hn
    rw [coeff_monomial,ite_eq_right (fun (h : index m = index n) => hm ((separate (List.mem_toFinset.mp hn) h.symm) ▸
      List.mem_toFinset.mp hn)),Nat.cast_zero,zero_mul]
  | plus _ _ h₁ h₂ =>
    simp only [gather,coeff_add,Nat.cast_add,add_mul,Finset.sum_add_distrib] at *
    convert h₁.add h₂ using 1 <;> ring

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
