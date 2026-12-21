module

public import J2.ThreeNinetyOne.Eleven.SepticCut

/-! # Truncation of the reference series at the seventh correction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Check.Box
namespace Series

/-- Exponents of p, q, the polar correction, the velocity error, and the gap. -/
abbrev Mon := ℕ × ℕ × ℕ × ℕ × ℕ

def index (m : Mon) :=
  9*m.1+64*m.2.1+177*m.2.2.1+94*m.2.2.2.1+178*m.2.2.2.2

def weight (m : Mon) :=
  m.1+7*m.2.1+19*m.2.2.1+m.2.2.2.1+2*m.2.2.2.2

def slots : List Mon :=
  (List.range 4).flatMap (fun j => (List.range (22-7*j)).map (fun i => (i,j,0,0,0))) ++
  [(0,0,1,0,0),(1,0,1,0,0),(0,0,0,1,0),(1,0,0,1,0),(2,0,0,1,0),
   (0,0,0,2,0),(0,0,0,0,1),(1,0,0,0,1)]

def layout : Wide.Layout := ⟨(1,1,1),198⟩

theorem unique : slots.Nodup := by decide +kernel

theorem inside : ∀ m ∈ slots, index m < 198 := by decide +kernel

def decode (i : ℕ) : Mon :=
  let t := i%9
  let j := if t ≤ 3 then t else if t = 5 then 1 else 0
  let k := if t = 6 then 1 else 0
  let l := if 4 ≤ t ∧ t ≤ 5 then 1 else if t = 8 then 2 else 0
  let m := if t = 7 then 1 else 0
  ((i-(64*j+177*k+94*l+178*m))/9,j,k,l,m)

theorem recover {m : Mon} (hi : index m < 198) : decode (index m) = m := by
  obtain ⟨a,b,c,d,e⟩ := m
  simp only [index] at hi ⊢
  let r := 9*a+64*b+177*c+94*d+178*e
  let t := b+6*c+4*d+7*e
  have ht : t < 9 := by unfold t; omega
  have he : r%9 = t := by
    have hu : r = 9*(a+7*b+19*c+10*d+19*e)+t := by unfold r t; ring
    rw [hu,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
  change decode r = _
  have hc : (c = 0 ∧ d = 0 ∧ e = 0) ∨ (c = 1 ∧ d = 0 ∧ e = 0 ∧ b = 0) ∨
      (c = 0 ∧ d = 1 ∧ e = 0 ∧ b ≤ 1) ∨ (c = 0 ∧ d = 2 ∧ e = 0 ∧ b = 0) ∨
      (c = 0 ∧ d = 0 ∧ e = 1 ∧ b = 0) := by
    by_cases hz : c = 0
    · by_cases hd : d = 0
      · by_cases h : e = 0 <;> omega
      by_cases h : d = 1 <;> omega
    omega
  have hj : (if r%9 ≤ 3 then r%9 else if r%9 = 5 then 1 else 0) = b := by
    rw [he]; unfold t; rcases hc with h|h|h|h|h <;> split_ifs <;> omega
  have hk : (if r%9 = 6 then 1 else 0) = c := by rw [he]; unfold t; rcases hc with h|h|h|h|h <;> split_ifs <;> omega
  have hl : (if 4 ≤ r%9 ∧ r%9 ≤ 5 then 1 else if r%9 = 8 then 2 else 0) = d := by
    rw [he]; unfold t; rcases hc with h|h|h|h|h <;> split_ifs <;> omega
  have hm : (if r%9 = 7 then 1 else 0) = e := by rw [he]; unfold t; rcases hc with h|h|h|h|h <;> split_ifs <;> omega
  simp only [decode,hj,hk,hl,hm,Prod.mk.injEq,and_true]
  unfold r
  omega

theorem separate {m n : Mon} (hm : m ∈ slots) (h : index m = index n) : m = n := by
  have hi := inside m hm
  rw [← recover hi,h,recover (h ▸ hi)]

structure Point (K : Type*) where
  p : K
  q : K
  r : K
  s : K
  z : K

def Point.value (ξ : Point K) (m : Mon) :=
  ξ.p^m.1*ξ.q^m.2.1*ξ.r^m.2.2.1*ξ.s^m.2.2.2.1*ξ.z^m.2.2.2.2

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

end Series

end Septic

end J2.ThreeNinetyOne.Eleven
