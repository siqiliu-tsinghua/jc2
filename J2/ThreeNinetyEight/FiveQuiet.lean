module

public import J2.ThreeNinetyEight.FiveRoots
public import J2.RatioMoment.Translation
public import J2.Poles.SingleMoment
public import J2.Poles.Forced

/-! # Separate the local moments through index twenty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Fives
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l : ℕ}

open scoped Classical

variable (h : IntegralAxis.UnitFace 5 6 11 9 2 P Q f J)

include h in
omit [CharZero K] [IsAlgClosed K] in
theorem principal : (border P).Monic ∧ (border P).natDegree = 55 :=
  ⟨by rw [h.first]; exact h.monic.pow _,by rw [h.first,natDegree_pow,h.degree]⟩

include h in
omit [CharZero K] [IsAlgClosed K] in
theorem order (hz : f.rootMultiplicity z = k) : (border P).rootMultiplicity z = 5*k := by
  rw [h.first,order_pow h.monic.ne_zero,hz]

include h in
omit [CharZero K] in
theorem move (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (past : ∀ j < i, Quiet P Q 512 j)
    (path : Shifts 5 6 9 k (center z P) (center z Q) U V)
    (hv : Value (center z P) (y K^j*center z Q) (5*k) 512 i v) :
    Value U (y K^j*V) (5*k) 512 i v := by
  have hm := Nat.mul_pos (by decide : 0 < 5) hk
  have hp := RatioMoment.before past (by decide) (principal h).1 (principal h).2
    (by decide) hm (order h hz)
  rw [← pow_one (center z P),← pow_one (center z Q)] at hp hv
  simpa only [pow_one] using hp.through hm path hv (H := y K^j) rfl

def base (i : ℕ) := i/16
def extra (i : ℕ) := 2*i/7-3-base i

include h in
theorem vanishes (hi : i ≤ 21) (past : ∀ j < i, Quiet P Q 512 j)
    (hz : 0 < f.rootMultiplicity z) (hm : f.rootMultiplicity z ≤ 3)
    (h₂ : 2 ≤ f.rootMultiplicity z → base i ≤ j)
    (h₃ : 3 ≤ f.rootMultiplicity z → base i+extra i ≤ j)
    (hv : Value (center z P) (y K^j*center z Q) (5*f.rootMultiplicity z) 512 i v) :
    v = 0 := by
  rcases show f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 2 ∨ f.rootMultiplicity z = 3
      by omega with he|he|he
  · rw [he] at hv
    exact light (h.source.single.centered z) (by omega) (l := 5) (by decide) (by omega)
      (by decide) (by decide) hv
  · rw [he] at hv
    obtain ⟨U,V,path,_,t⟩ := (h.chart he (by decide)).forced
      (by decide +kernel) (by decide : Nat.Coprime 16 3) rfl
    have hw := move h he (by decide) past path hv
    have hy : Bound (inward 16 3) (y K^j) (-((16:ℤ)*↑(base i))) := by
      have := h₂ he.ge
      exact ((bound_y K (inward 16 3)).pow j).mono (by rw [inward_one]; omega)
    exact hw.early (by decide) t.ap t.bp t.first (hy.initial_mul t.second).1
      (by unfold base; omega) (by unfold base; omega)
  rw [he] at hv
  obtain ⟨U,V,path,_,t⟩ := (h.chart he (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 7 2) rfl
  have hw := move h he (by decide) past path hv
  have hy : Bound (inward 7 2) (y K^j) (-((7:ℤ)*↑(base i+extra i))) := by
    have := h₃ he.ge
    exact ((bound_y K (inward 7 2)).pow j).mono (by rw [inward_one]; omega)
  exact hw.early (by decide) t.ap t.bp t.first (hy.initial_mul t.second).1
    (by unfold extra base; omega) (by unfold extra base; omega)

omit [Field K] [CharZero K] [IsAlgClosed K] in
theorem counted (s t : Finset K) (hs : s.card ≤ m) (n : ℕ) :
    (∑ z ∈ t, if z ∈ s then n else 0) ≤ m*n := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Finset.card_le_card
    (show t.filter (· ∈ s) ⊆ s from fun x hx => (Finset.mem_filter.mp hx).2)).trans hs)

include h in
theorem sparse (s : Sizes f) (hi : i ≤ 21) (past : ∀ j < i, Quiet P Q 512 j) :
    Sparse P Q 55 512 55 66 i := by
  obtain ⟨S,hS,hs⟩ := s.two
  obtain ⟨T,hT,ht⟩ := s.three
  refine ⟨fun z => (if z ∈ S then base i else 0)+(if z ∈ T then extra i else 0),
    4*base i+2*extra i,?_,?_,?_⟩
  · rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (counted _ _ hS _) (counted _ _ hT _)
  · interval_cases i <;> decide
  intro z hz j v hj hv
  dsimp only at hj
  rw [GD.root_mem (principal h).1.ne_zero,order h (z := z) rfl] at hz
  rw [order h (z := z) rfl] at hv
  refine vanishes h hi past (by omega) (s.max _) ?_ ?_ hv
  · intro h₂
    rw [ite_eq_left (hs z h₂)] at hj
    omega
  intro h₃
  rwa [ite_eq_left (hs z (by omega)),ite_eq_left (ht z h₃)] at hj

include h in
theorem quiet (s : Sizes f) (hi : i ≤ 21) : Quiet P Q 512 i := by
  have hu := quiet_power_of (l := 1) (γ := 1) (E' := 0) (F' := 0) h.source (by decide)
    h.low h.high (principal h).1 (principal h).2 (by decide) (by decide) rfl rfl (by decide)
    (i := i) (N := 512) (by omega)
  simp only [pow_one,Nat.mul_one] at hu
  exact hu fun _ hj => sparse h s (hj.trans hi)

end J2.ThreeNinetyEight.Fives
