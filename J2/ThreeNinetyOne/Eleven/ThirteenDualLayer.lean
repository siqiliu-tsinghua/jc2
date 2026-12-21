module

public import J2.ThreeNinetyOne.Eleven.ThirteenDual

/-! # Arithmetic with a bound on unaccompanied inverse multipliers -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Narrow Check.Box
namespace Dual

variable {ξ : Point K} {P Q : Polynomial ℕ} {l m : ℕ}


structure Bound (O : ValuationSubring K) (ξ : Point K) (d : K) : Prop where
  small : ξ.Small O
  seven : Red O (d*7) 0
  drop : ∀ m, allowed 1 m → ¬useMon m → Red O (d*ξ.value m) 0

def Stores (ξ : Point K) (n : ℕ) (r : Code) (a : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval radix ≡ r.value [MOD layout.bank] ∧ f.eval 1 = r.mass ∧ Expr ξ n f a

theorem store_atom (ξ : Point K) (m : Mon) (i : ℕ) (hm : allowed n m) : Stores ξ n (atom m i) (i*ξ.value m) := by
  refine ⟨monomial (index m) i,?_,?_,.atom _ _ hm⟩
  · simp [Seven.atom,Narrow.atom,Code.index,layout,← C_mul_X_pow_eq_monomial,Nat.ModEq]
  simp [Seven.atom,Narrow.atom,← C_mul_X_pow_eq_monomial]

theorem store_nat (ξ : Point K) (n : ℕ) (i : ℕ) :
    Stores ξ n (Narrow.atom layout 0 0 0 0 i) i := by
  have hv : ξ.value 0 = 1 := by simp [Point.value]
  have h := store_atom ξ 0 i (allowed.zero n)
  rw [hv,mul_one] at h
  exact h

theorem Stores.add {r s : Code} (hr : Stores ξ n r a) (hs : Stores ξ n s b) :
    Stores ξ n (Code.plus r s) (a+b) := by
  obtain ⟨f,hf,h₁,h₂⟩ := hr
  obtain ⟨g,hg,k₁,k₂⟩ := hs
  exact ⟨f+g,by rw [Polynomial.eval_add]; exact hf.add hg,
    by rw [Polynomial.eval_add,h₁,k₁];rfl,.plus h₂ k₂⟩

theorem Stores.mul {r s : Code} (hr : Stores ξ n r a) (hs : Stores ξ k s b) :
    Stores ξ (n+k) (times layout r s) (a*b) := by
  obtain ⟨f,hf,h₁,h₂⟩ := hr
  obtain ⟨g,hg,k₁,k₂⟩ := hs
  refine ⟨f*g,?_,by rw [Polynomial.eval_mul,h₁,k₁];rfl,h₂.mul k₂⟩
  rw [Polynomial.eval_mul]
  exact (hf.mul hg).trans (Nat.mod_modEq _ _).symm

theorem Stores.weaken {r : Code} (h : Stores ξ n r a) (hn : n ≤ k) :
    Stores ξ k r a := by
  obtain ⟨f,hf,hm,ha⟩ := h
  exact ⟨f,hf,hm,ha.weaken hn⟩

structure Bin where
  code : Code

instance : NatCast Bin := ⟨fun i => ⟨Seven.atom 0 (i%7)⟩⟩
instance : Add Bin := ⟨fun r s => ⟨Code.plus r.code s.code⟩⟩
instance : Mul Bin := ⟨fun r s => ⟨times layout r.code s.code⟩⟩
instance : Sub Bin := ⟨fun r s => r+((6:ℕ):Bin)*s⟩

variable {fr : Bound O ξ d} {r s : Bin}

def Holds (_ : Bound O ξ d) (n : ℕ) (r : Bin) (a : K) : Prop :=
  ∃ b A B, Stores ξ n r.code b ∧ Red O a A ∧ Red O b B ∧ Red O (d*(a-b)) 0

theorem Holds.weaken (h : Holds fr n r a) (hn : n ≤ k) : Holds fr k r a := by
  obtain ⟨u,_,_,hu,ha,hb,hc⟩ := h
  exact ⟨_,_,_,hu.weaken hn,ha,hb,hc⟩

theorem num (fr : Bound O ξ d) (n i : ℕ) : Holds fr n (i:Bin) (i:K) := by
  refine ⟨_,_,_,store_nat ξ n (i%7),Red.nat O i,Red.nat O _,?_⟩
  have he := congrArg (Nat.cast (R:=K)) (Nat.mod_add_div i 7)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  convert fr.seven.mul (Red.nat O (i/7)) using 1
  · linear_combination d * he.symm
  rw [zero_mul]

theorem Holds.add (hr : Holds fr n r a) (hs : Holds fr n s b) :
    Holds fr n (r+s) (a+b) := by
  obtain ⟨u,_,_,hu,ha,ha',hp⟩ := hr
  obtain ⟨v,_,_,hv,hb,hb',hq⟩ := hs
  refine ⟨_,_,_,hu.add hv,ha.add hb,ha'.add hb',?_⟩
  convert hp.add hq using 1 <;> ring

theorem Holds.sub (hr : Holds fr n r a) (hs : Holds fr n s b) :
    Holds fr n (r-s) (a-b) := by
  obtain ⟨u,_,_,hu,ha,ha',hp⟩ := hr
  obtain ⟨v,_,_,hv,hb,hb',hq⟩ := hs
  refine ⟨_,_,_,hu.add (((store_nat ξ 0 6).mul hv).weaken (by omega)),ha.sub hb,ha'.add ((Red.nat O 6).mul hb'),?_⟩
  simp only [Nat.cast_ofNat]
  convert (hp.sub hq).sub (fr.seven.mul hb') using 1 <;> ring

theorem Holds.mul (hr : Holds fr n r a) (hs : Holds fr k s b) :
    Holds fr (n+k) (r*s) (a*b) := by
  obtain ⟨u,_,_,hu,ha,ha',hp⟩ := hr
  obtain ⟨v,_,_,hv,hb,hb',hq⟩ := hs
  refine ⟨_,_,_,hu.mul hv,ha.mul hb,ha'.mul hb',?_⟩
  convert (ha'.mul hq).add (hb.mul hp) using 1 <;> ring

theorem rules (fr : Bound O ξ d) : Rules (Holds fr 0) :=
  ⟨num fr 0,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => h.mul h'⟩

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
