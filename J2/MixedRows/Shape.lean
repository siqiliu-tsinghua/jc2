module

public import J2.MixedRows.High
public import J2.Critical.Eighth

/-! # Recognizing a translated square and cube in the first eight rows -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Residue Fold FoldPlane Sixteen

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {P Q H A : Plane K} {c d : K}

def seedPlane (K : Type*) [Field K] : Plane K :=
  pack 4 0 fun k m => if m = 0 then (start 4 k : K) else 0

def Flat (H : Plane K) := ∀ k m, 0 < m → tab H k m = 0

theorem seed_tab (k m : ℕ) :
    tab (seedPlane K) k m = if m = 0 then (start 4 k : K) else 0 := by
  rw [seedPlane,tab_pack]
  intro i j hn
  by_contra! he
  split at hn
  · rw [start,List.getElem?_eq_none (by change 5 ≤ i; omega)] at hn
    simp at hn
  contradiction

theorem seed_flat : Flat (seedPlane K) :=
  fun k m hm => (seed_tab k m).trans (ite_eq_right hm.ne')

theorem seed_border [CharP K 103] : border (seedPlane K) = angle 40 := by
  ext k
  rw [FiveRows.tab_border,seed_tab,ite_eq_left rfl,angle_coeff]

theorem Flat.mul (h : Flat H) (g : Flat A) : Flat (H*A) := by
  intro k m hm
  rw [tab_mul,Fold.row]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = 0
  · rw [hj,Nat.sub_zero,g _ _ hm,mul_zero]
  rw [h _ _ (by omega),mul_zero,zero_mul]

theorem Flat.launch {u : ℕ → K} (ha : Flat A) (hc : ∀ i, tab A i 0 = u i)
    (n : ℕ) (c : K) (k m : ℕ) :
    tab (FoldPlane.launch n c A) k m = if n ≤ k ∧ m = n then c*u (k-n) else 0 := by
  rw [tab_launch]
  by_cases hm : m = n
  · subst m; simp [hc]
  split_ifs <;> first | omega | rfl | rw [ha _ _ (by omega),mul_zero]

theorem flat_one : Flat (1 : Plane K) := by
  have he : (1 : Plane K) = x K^0*y K^0 := by simp
  intro k m hm
  rw [he,tab,entry_xy,ite_eq_right (by omega)]

theorem tab_one (k : ℕ) : tab (1 : Plane K) k 0 = if k = 0 then 1 else 0 := by
  rw [← FiveRows.tab_border,map_one,coeff_one]

def Shape (T : Board K) (v : K) : Prop :=
  (∀ k m, 0 < m → m ≤ 8 → T 8 k m =
    (if 4 ≤ k ∧ m = 4 then (76*v)*(start 4 (k-4) : K) else 0) +
    (if 8 ≤ k ∧ m = 8 then (35*v^2)*(if k-8 = 0 then 1 else 0) else 0)) ∧
  (∀ k m, 0 < m → m ≤ 8 → T 9 k m =
    (if 4 ≤ k ∧ m = 4 then (11*v)*(start 8 (k-4) : K) else 0) +
    (if 8 ≤ k ∧ m = 8 then (4*v^2)*(start 4 (k-8) : K) else 0))

theorem compare_rows {B D : Plane K} (ha : Flat A) (hh : border P = border A)
    (hb : x K^4 ∣ B) (hd : x K^8 ∣ D)
    (he : ∀ k m, 0 < m → m ≤ 8 → tab P k m = tab B k m + tab D k m) :
    Agree 9 P (A+B+D) := by
  apply tab_dvd
  intro k m hm
  rw [tab,entry_sub,entry_add,entry_add,← tab,← tab,← tab,← tab,sub_eq_zero]
  cases m with
  | zero =>
    rw [show tab B k 0 = 0 from x_dvd_entry hb (by decide) k,
      show tab D k 0 = 0 from x_dvd_entry hd (by decide) k,add_zero,add_zero,
      ← FiveRows.tab_border,← FiveRows.tab_border,hh]
  | succ j => rw [ha _ _ (Nat.succ_pos _),zero_add,he _ _ (Nat.succ_pos _) (by omega)]

theorem Shape.expand [CharP K 103] (h : Shape T c) (g : Reduced T) (hp : tab P = T 8)
    (hq : tab Q = T 9) (hb : border P = angle 40^2) (hd : border Q = angle 40^3) :
    Agree 9 P (seedPlane K^2+launch 4 (76*c) (seedPlane K)+launch 8 (35*c^2) 1) ∧
    Agree 9 Q (seedPlane K^3+launch 4 (11*c) (seedPlane K^2)+launch 8 (4*c^2) (seedPlane K)) := by
  have h₀ (k : ℕ) : tab (seedPlane K) k 0 = (start 4 k : K) := by
    rw [seed_tab,ite_eq_left rfl]
  have h₁ : Flat (seedPlane K^2) := by rw [sq]; exact seed_flat.mul seed_flat
  have h₂ (k : ℕ) : tab (seedPlane K^2) k 0 = (start 8 k : K) := by
    rw [← FiveRows.tab_border,map_pow,seed_border,← hb,FiveRows.tab_border,hp,g.corner]
  constructor
  · refine compare_rows h₁ (by rw [map_pow,seed_border,hb]) (launch_dvd ..) (launch_dvd ..) ?_
    intro k m hm hl
    rw [hp,h.1 k m hm hl,seed_flat.launch h₀,flat_one.launch tab_one]
  have h₃ : Flat (seedPlane K^3) := by rw [pow_succ]; exact h₁.mul seed_flat
  refine compare_rows h₃ (by rw [map_pow,seed_border,hd]) (launch_dvd ..) (launch_dvd ..) ?_
  intro k m hm hl
  rw [hq,h.2 k m hm hl,h₁.launch h₂,seed_flat.launch h₀]

end J2.MixedRows
