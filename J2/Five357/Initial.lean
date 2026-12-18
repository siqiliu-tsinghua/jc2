module

public import J2.Five357.Scale

/-! # The residue corner and projective reduction of the ten lower layers -/

@[expose] public section
noncomputable section
namespace J2.Five357
open Fold Good IsLocalRing

def seed : ℕ → List ℕ
  | 0 => [1,1,32]
  | 1 => [1,20,10,16,33,24]
  | 2 => [0,0,0,0,0,0,0,11]
  | _ => []

def initial (r k : ℕ) := (seed r)[k]?.getD 0

variable {K : Type*} [Field K] {T : Board K} {r k m : ℕ} {A : ValuationSubring K}

theorem small (h : cell r k m = true) : r < 3 ∧ k < 8 := by
  unfold cell at h
  rw [decide_eq_true_eq] at h
  omega

theorem Actual.red_initial [CharZero K] (h : Actual T)
    (hl : T 0 0 0 = 1) (hr : T 1 0 0 = 1) (ht : T 0 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 41 ∧
      ∀ r k, Red A (T r k 0) (initial r k) := by
  have ha := h.angle hl hr
  obtain ⟨A,hA,hb⟩ := ha.reduce ht
  have hf (k : ℕ) : Red A (T 0 k 0) (initial 0 k) := by
    rcases le_or_gt k 2 with hk|hk
    · interval_cases k
      · rw [hl]; simpa [initial,seed] using Red.one A
      · rw [ht]; simpa [initial,seed] using Red.one A
      · simpa [initial,seed] using hb
    rw [ha.width k hk,initial,List.getElem?_eq_none (by change 3 ≤ k; omega)]
    simp [Red.zero]
  have hg : ∀ k ≤ 5, Red A (T 1 k 0) (initial 1 k) :=
    ha.toHead.reduce (p := 41) (n := 5) (by decide) (by decide) (by decide)
      (f := initial 0) (g := initial 1) (fun i _ => hf i) rfl (by decide +kernel)
  refine ⟨A,hA,fun r k => ?_⟩
  match r with
  | 0 => exact hf k
  | 1 =>
    rcases le_or_gt k 5 with hk|hk
    · exact hg k hk
    rw [ha.height k hk,initial,List.getElem?_eq_none (by change 6 ≤ k; omega)]
    simp [Red.zero]
  | 2 =>
    by_cases hk : k = 7
    · subst k
      rw [h.corner_eq]
      have he : -(↑(initial 0 2)*↑(initial 1 5):ResidueField A) = initial 2 7 := by
        simpa only [map_neg,map_mul,map_natCast] using
          (congrArg (ZMod.castHom (dvd_refl 41) (ResidueField A)) (by decide +kernel :
            -(↑(initial 0 2)*↑(initial 1 5):ZMod 41) = initial 2 7))
      rw [← he]
      exact ((hf _).mul (hg _ le_rfl)).neg
    have hz : T 2 k 0 = 0 := by
      by_contra hn
      have hh := h.sparse 2 k 0 (by decide) hn
      simp [cell,hk] at hh
    have he : initial 2 k = 0 := by
      rcases lt_or_ge k 8 with h₁|h₁
      · interval_cases k <;> first | rfl | contradiction
      rw [initial,List.getElem?_eq_none (show (seed 2).length ≤ k from h₁)]
      rfl
    rw [hz,he,Nat.cast_zero]
    exact Red.zero A
  | i+3 =>
    have hz : T (i+3) k 0 = 0 := by
      by_contra hn
      have hh := (small (h.sparse _ _ _ (by decide) hn)).1
      omega
    rw [hz,show initial (i+3) k = 0 by simp [initial,seed],Nat.cast_zero]
    exact Red.zero A

abbrev Slot := Fin 3 × Fin 8 × Fin 10

def wt (i : Slot) := i.2.2.val+1
def data (T : Board K) (i : Slot) := T i.1.val i.2.1.val (wt i)

structure Reduced (T : Board K) : Prop extends Rows T where
  corner : ∀ r k, T r k 0 = initial r k
  alive : ∃ i : Slot, data T i ≠ 0

theorem Rows.red {U : Board (ResidueField A)} (h : Rows T)
    (ht : ∀ r k m, m ≤ 10 → Red A (T r k m) (U r k m)) : Rows U := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r k m hm hn
    exact h.sparse r k m hm ((ht _ _ _ hm).ne hn)
  · intro k m hm
    have he := ht 2 k m hm
    rw [h.jac _ _ hm] at he
    apply he.unique
    refine red_range fun i _ => red_range fun j hj => ?_
    exact (((Red.int A _).mul (ht 0 i j (hj.trans hm))).mul (ht 1 _ _ ((Nat.sub_le m j).trans hm)))
  · have he := (ht 0 2 0 (by decide)).mul (ht 2 6 4 (by decide))
    rw [h.link] at he
    have h₂ : Red A 2 2 := by simpa using Red.nat A 2
    exact he.unique ((h₂.mul (ht 0 1 4 (by decide))).mul (ht 2 7 0 (by decide)))
  · have he := (ht 2 6 4 (by decide)).pow 2
    rw [h.square] at he
    have h₄ : Red A 4 4 := by simpa using Red.nat A 4
    exact he.unique ((h₄.mul (ht 2 7 0 (by decide))).mul (ht 2 5 8 (by decide)))

theorem Actual.reduce [CharZero K] [IsAlgClosed K] (h : Actual T) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 41 ∧
      ∃ U : Board (ResidueField A), Reduced U := by
  obtain ⟨V,hv,hl,hr,ht⟩ := h.normalize
  obtain ⟨A,hA,hg⟩ := hv.red_initial hl hr ht
  have ha : ∃ i : Slot, data V i ≠ 0 := ⟨(2,4,9),hv.last⟩
  obtain ⟨d,_,hd,i,hi⟩ := weighted A (data V) wt (fun i => Nat.succ_pos _) ha
  let W := Five357.stretch 1 1 1 d V
  have hw : Rows W := hv.toRows.stretch 1 1 1 d
  have scale_eq (r k m : ℕ) : W r k m = V r k m*d^m := by simp [W,Five357.stretch,scale]
  have h₀ (r k : ℕ) : Red A (W r k 0) (initial r k) := by
    simpa only [scale_eq,pow_zero,mul_one] using hg r k
  have hint (r k m : ℕ) (hm : m ≤ 10) : W r k m ∈ A := by
    by_cases hn : W r k m = 0
    · rw [hn]; exact zero_mem _
    have hh := small (hw.sparse _ _ _ hm hn)
    cases m with
    | zero => exact (h₀ r k).mem
    | succ m =>
      rw [scale_eq]
      exact hd (⟨r,hh.1⟩,⟨k,hh.2⟩,⟨m,by omega⟩)
  let U : Board (ResidueField A) := fun r k m =>
    if hm : m ≤ 10 then residue A ⟨W r k m,hint r k m hm⟩ else 0
  have hu (r k m : ℕ) (hm : m ≤ 10) : Red A (W r k m) (U r k m) := by
    rw [show U r k m = _ from dite_eq_left hm]
    exact ⟨_,rfl,rfl⟩
  refine ⟨A,hA,U,hw.red hu,fun r k => (hu _ _ _ (Nat.zero_le _)).unique (h₀ r k),i,?_⟩
  have hi' : data W i = 1 := by simpa only [data,scale_eq] using hi
  have hh : Red A (data W i) (data U i) := hu _ _ _ (by unfold wt; omega)
  rw [hi'] at hh
  exact (hh.unique (Red.one _)).trans_ne one_ne_zero

end J2.Five357
