module

public import J2.Fourteen360.Normalize
public import J2.Fourteen360.Reduction

/-! # Reduction to a fixed corner over characteristic 61 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Good IsLocalRing

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

variable {A : ValuationSubring K}

def seed (r k : ℕ) : ℕ :=
  if r = 0 then [1,1,6,24,36][k]?.getD 0 else [1,22,58,21,26,17,3,32][k]?.getD 0

structure Reduced (F G : Series K) (L : K) : Prop extends Rows F G L where
  headF : ∀ k, F k 0 = seed 0 k
  headG : ∀ k, G k 0 = seed 1 k
  alive : L ≠ 0 ∨ ∃ k m, 1 ≤ m ∧ m ≤ 8 ∧ (F k m ≠ 0 ∨ G k m ≠ 0)

theorem Actual.initial [CharZero K] (h : Actual F G L)
    (hl : F 0 0 = 1) (hr : G 0 0 = 1) (ht : F 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 61 ∧
      (∀ k, Red A (F k 0) (seed 0 k)) ∧ ∀ k, Red A (G k 0) (seed 1 k) := by
  have ha := h.angle hl hr
  obtain ⟨A,hA,hb,hc,hd⟩ := ha.reduce ht
  have hf (k : ℕ) : Red A (F k 0) (seed 0 k) := by
    rcases le_or_gt k 4 with hk|hk
    · interval_cases k
      · rw [hl]; simpa [seed] using Red.one A
      · rw [ht]; simpa [seed] using Red.one A
      · simpa [seed] using hb
      · simpa [seed] using hc
      · simpa [seed] using hd
    rw [ha.width k hk,seed,ite_eq_left rfl,List.getElem?_eq_none (by change 5 ≤ k; omega)]
    simp [Red.zero]
  have hg : ∀ k ≤ 7, Red A (G k 0) (seed 1 k) :=
    ha.toHead.reduce (p := 61) (n := 7) (by decide) (by decide) (by decide)
      (f := seed 0) (g := seed 1) (fun i _ => hf i) rfl (by decide +kernel)
  refine ⟨A,hA,hf,fun k => ?_⟩
  rcases le_or_gt k 7 with hk|hk
  · exact hg k hk
  rw [ha.height k hk,seed,ite_eq_right (by decide),List.getElem?_eq_none (by change 8 ≤ k; omega)]
  simp [Red.zero]

private abbrev Slot := Option (Bool × Fin 11 × Fin 8)

private def wt : Slot → ℕ
  | none => 1
  | some (_,_,i) => i.val+1

private def data (F G : Series K) (L : K) : Slot → K
  | none => L
  | some (false,k,i) => F k.val (i.val+1)
  | some (true,k,i) => G k.val (i.val+1)

private theorem residues (A : ValuationSubring K) (F : Series K)
    (hf : ∀ k m, m ≤ 8 → F k m ∈ A) : ∃ U, Reads A F U := by
  let U : Series (ResidueField A) := fun k m =>
    if hm : m ≤ 8 then residue A ⟨F k m,hf k m hm⟩ else 0
  refine ⟨U,fun k m hm => ?_⟩
  rw [show U k m = _ from dite_eq_left hm]
  exact ⟨_,rfl,rfl⟩

theorem Actual.specialize [IsAlgClosed K] (h : Actual F G L) (A : ValuationSubring K)
    (hf : ∀ k, Red A (F k 0) (seed 0 k)) (hg : ∀ k, Red A (G k 0) (seed 1 k)) :
    ∃ (U V : Series (ResidueField A)) (D : ResidueField A), Reduced U V D := by
  have hp (i : Slot) : 0 < wt i := by cases i <;> simp [wt]
  obtain ⟨d,_,hd,i,hi⟩ := weighted A (data F G L) wt hp ⟨none,h.unit⟩
  have hx (F : Series K) (k m : ℕ) : scale 1 1 d F k m = F k m*d^m := by simp [scale]
  have h₁ (k : ℕ) : Red A (scale 1 1 d F k 0) (seed 0 k) := by simpa [scale] using hf k
  have h₂ (k : ℕ) : Red A (scale 1 1 d G k 0) (seed 1 k) := by simpa [scale] using hg k
  have h₃ : L*d ∈ A := by simpa [wt,data] using hd none
  obtain ⟨D,hD⟩ := Red.exists_of_mem h₃
  have hm := h.toRows.scale 1 1 1 d
  obtain ⟨U,hU⟩ := residues A (scale 1 1 d F) (by
    intro k m hu
    by_cases hz : scale 1 1 d F k m = 0
    · rw [hz]; exact zero_mem _
    have hk := of_decide_eq_true (hm.first k m hu hz)
    cases m with
    | zero => exact (h₁ k).mem
    | succ m =>
      rw [hx]
      exact hd (some (false,⟨k,by omega⟩,⟨m,by omega⟩)))
  obtain ⟨V,hV⟩ := residues A (scale 1 1 d G) (by
    intro k m hu
    by_cases hz : scale 1 1 d G k m = 0
    · rw [hz]; exact zero_mem _
    have hk := of_decide_eq_true (hm.second k m hu hz)
    cases m with
    | zero => exact (h₂ k).mem
    | succ m =>
      rw [hx]
      exact hd (some (true,⟨k,by omega⟩,⟨m,by omega⟩)))
  refine ⟨U,V,D,hm.red hU hV hD,fun k => (hU k 0 (by decide)).unique (h₁ k),
    fun k => (hV k 0 (by decide)).unique (h₂ k),?_⟩
  rcases i with _|⟨r,k,m⟩
  · have hh : L*d = 1 := by simpa [data,wt] using hi
    exact Or.inl ((hD.eq (Red.one A) hh).trans_ne one_ne_zero)
  right
  refine ⟨k.val,m.val+1,by omega,by omega,?_⟩
  cases r
  · left
    exact ((hU _ _ (by omega)).eq (Red.one A) (by rw [hx]; exact hi)).trans_ne one_ne_zero
  right
  exact ((hV _ _ (by omega)).eq (Red.one A) (by rw [hx]; exact hi)).trans_ne one_ne_zero

theorem Actual.reduce [CharZero K] [IsAlgClosed K] (h : Actual F G L) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 61 ∧
      ∃ (U V : Series (ResidueField A)) (D : ResidueField A), Reduced U V D := by
  obtain ⟨F',G',hv,hl,hr,ht⟩ := h.normalize
  obtain ⟨A,hA,hf,hg⟩ := hv.initial hl hr ht
  exact ⟨A,hA,hv.specialize A hf hg⟩

end J2.Fourteen360
