module

public import J2.ThreeNinetyOne.Eleven.ThirteenJet
public import J2.ThreeNinetyOne.Eleven.ThirteenSevenRadix

/-! # A seven-variable truncation through weight twenty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single Check.Box
namespace Seven

/-- The two new coordinates are the coefficients at positions zero and two
of the third high column. -/
abbrev Mon := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

set_option synthInstance.maxSize 512 in
instance : DecidableEq Mon := inferInstanceAs (DecidableEq (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))

def weight (m : Mon) :=
  3*m.1+3*m.2.1+4*m.2.2.1+5*m.2.2.2.1+6*m.2.2.2.2.1+6*m.2.2.2.2.2.1+6*m.2.2.2.2.2.2

def index (m : Mon) :=
  1023*m.1+1024*m.2.1+1422*m.2.2.1+1786*m.2.2.2.1+
    2060*m.2.2.2.2.1+2102*m.2.2.2.2.2.1+2120*m.2.2.2.2.2.2

def layout : Narrow.Layout := ⟨(1,1,1),7502⟩

def slots : List Mon :=
  (List.range 4).flatMap fun k =>
  (List.range (4-k)).flatMap fun j =>
  (List.range (4-k-j)).flatMap fun c =>
  let n := 21-6*k-6*j-6*c
  (List.range (n/5+1)).flatMap fun b =>
  (List.range ((n-5*b)/4+1)).flatMap fun a =>
  (List.range ((n-5*b-4*a)/3+1)).flatMap fun t =>
  (List.range ((n-5*b-4*a-3*t)/3+1)).map fun s => (s,t,a,b,c,j,k)

theorem member (m : Mon) : m ∈ slots ↔ weight m ≤ 21 := by
  obtain ⟨s,t,a,b,c,j,k⟩ := m
  simp [slots,weight]
  omega

theorem inside {m : Mon} (hm : m ∈ slots) : index m < 7502 := by
  rw [member] at hm
  have h : 5*index m ≤ 1786*weight m := by unfold weight index; omega
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem unique : (slots.map index).Nodup := by decide +kernel

theorem separate {m n : Mon} (hm : m ∈ slots) (h : index m = index n) : m = n := by
  have ht := inside hm
  have hn : n ∈ slots := by
    rw [member]
    have hb : 341*weight n ≤ index n := by unfold weight index; omega
    omega
  exact List.inj_on_of_nodup_map unique hm hn h

structure Point (K : Type*) where
  s : K
  t : K
  a : K
  b : K
  c : K
  j : K
  k : K

def Point.value (ξ : Point K) (m : Mon) :=
  ξ.s^m.1*ξ.t^m.2.1*ξ.a^m.2.2.1*ξ.b^m.2.2.2.1*
    ξ.c^m.2.2.2.2.1*ξ.j^m.2.2.2.2.2.1*ξ.k^m.2.2.2.2.2.2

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

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
