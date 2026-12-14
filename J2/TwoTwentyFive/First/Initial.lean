module

public import J2.TwoTwentyFive.First.Sheet

/-! # The four leading rows at the prescribed residue place -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Fold Good IsLocalRing

def seed (r : ℕ) : List ℕ :=
  match r with
  | 1 => [1,26]
  | 2 => [1,9,38]
  | 5 => [1,1,5,7,4]
  | 9 => [1,19,8,17,1,32,35,15]
  | _ => []

def start (r k : ℕ) := (seed r)[k]?.getD 0

variable {K : Type*} [Field K] {T : Board K} {r k m : ℕ}
variable {A : ValuationSubring K}

theorem cell_first (h : cell r k 0 = true) : k < (seed r).length := by
  obtain ⟨h₁,h₂⟩ := cell_spec.mp h
  rcases h₁ with rfl|rfl|rfl|rfl <;> norm_num [seed,height] at * <;> omega

theorem Actual.red_initial [CharZero K] (h : Actual T) (ht : T 5 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 43 ∧
      ∀ r k, Red A (T r k 0) (start r k) := by
  obtain ⟨A,hA,hb,hc,hd⟩ := h.angle.reduce ht
  have he (k : ℕ) : Red A (T 5 k 0) (start 5 k) := by
    rcases le_or_gt k 4 with hk|hk
    · interval_cases k
      · rw [h.angle.left]; simpa [start,seed] using Red.one A
      · rw [ht]; simpa [start,seed] using Red.one A
      · simpa [start,seed] using hb
      · simpa [start,seed] using hc
      · simpa [start,seed] using hd
    rw [h.angle.width _ hk,start,List.getElem?_eq_none (by change 5 ≤ k; omega)]
    simp [Red.zero]
  have hg : ∀ k ≤ 7, Red A (T 9 k 0) (start 9 k) :=
    h.angle.toHead.reduce (p := 43) (n := 7) (by decide) (by decide) (by decide)
      (f := start 5) (g := start 9) (fun j _ => he j) rfl (by decide +kernel)
  have h₁ := log_head (k := 1) (r := 1) (s := 9)
    (h.base 1 (by decide)) (h.base 9 (by decide)) (fun j hj =>
      h.moment 1 (.inl rfl) j 0 (by decide) (by omega))
  have h₂ := log_head (k := 2) (r := 2) (s := 9)
    (h.base 2 (by decide)) (h.base 9 (by decide)) (fun j hj =>
      h.moment 2 (.inr rfl) j 0 (by decide) (by omega))
  have hi := h₁.reduce (p := 43) (n := 1) (by decide) (by decide) le_rfl
    (f := start 9) (g := start 1) (fun j hj => hg j (by omega)) rfl (by decide +kernel)
  have hj := h₂.reduce (p := 43) (n := 2) (by decide) (by decide) le_rfl
    (f := start 9) (g := start 2) (fun j hj => hg j (by omega)) rfl (by decide +kernel)
  refine ⟨A,hA,fun r k => ?_⟩
  rcases lt_or_ge k (seed r).length with hk|hk
  · unfold seed at hk
    split at hk
    · exact hi k (by change k < 2 at hk; omega)
    · exact hj k (by change k < 3 at hk; omega)
    · exact he k
    · exact hg k (by change k < 8 at hk; omega)
    · contradiction
  have hn : T r k 0 = 0 := by
    by_contra hn
    exact (cell_first (h.sparse _ _ _ (by decide) hn)).not_ge hk
  rw [hn,start,List.getElem?_eq_none hk]
  simp [Red.zero]

abbrev Slot := Fin 10 × Fin 10 × Fin 6

def wt (i : Slot) := i.2.2.val+1
def data (T : Board K) (i : Slot) := T i.1.val i.2.1.val (wt i)

structure Reduced (T : Board K) : Prop extends Rows T where
  corner : ∀ r k, T r k 0 = start r k
  alive : ∃ i : Slot, data T i ≠ 0

theorem Rows.red {U : Board (ResidueField A)} (h : Rows T)
    (ht : ∀ r k m, m ≤ 6 → Red A (T r k m) (U r k m)) : Rows U := by
  refine ⟨?_,?_,?_⟩
  · intro r k m hm hn
    exact h.sparse r k m hm ((ht _ _ _ hm).ne hn)
  · intro k m hm hk
    apply row_reduce _ _ (h.jac k m hm hk)
    all_goals exact fun i j hj => ht _ _ _ (hj.trans hm)
  · intro n hn k m hm hk
    apply row_reduce _ _ (h.moment n hn k m hm hk)
    all_goals exact fun i j hj => ht _ _ _ (hj.trans hm)

theorem Actual.reduce [CharZero K] [IsAlgClosed K] (h : Actual T) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 43 ∧
      ∃ U : Board (ResidueField A), Reduced U := by
  obtain ⟨V,hv,hone⟩ := normalize h
  obtain ⟨A,hA,hg⟩ := hv.red_initial hone
  have ha : ∃ i, data V i ≠ 0 := ⟨(5,1,5),hv.sixth⟩
  obtain ⟨d,_,hd,i,hi⟩ := weighted A (data V) wt (fun i => Nat.succ_pos _) ha
  let W := stretch 1 d V
  have hw : Rows W := hv.stretch 1 d
  have h₀ (r k : ℕ) : Red A (W r k 0) (start r k) := by
    simpa only [W,stretch,scale,one_pow,pow_zero,mul_one] using hg r k
  have hint (r k m : ℕ) (hm : m ≤ 6) : W r k m ∈ A := by
    by_cases hn : W r k m = 0
    · rw [hn]; exact zero_mem _
    have hh := cell_spec.mp (hw.sparse _ _ _ hm hn)
    cases m with
    | zero => exact (h₀ r k).mem
    | succ m =>
      have he := hd (⟨r,by omega⟩,⟨k,by omega⟩,⟨m,by omega⟩)
      simpa only [W,stretch,scale,data,wt,one_pow,mul_one] using he
  let U : Board (ResidueField A) := fun r k m =>
    if hm : m ≤ 6 then residue A ⟨W r k m,hint r k m hm⟩ else 0
  have hu (r k m : ℕ) (hm : m ≤ 6) : Red A (W r k m) (U r k m) := by
    rw [show U r k m = _ from dite_eq_left hm]
    exact ⟨_,rfl,rfl⟩
  refine ⟨A,hA,U,hw.red hu,fun r k => (hu _ _ _ (by decide)).unique (h₀ r k),i,?_⟩
  have hi' : data W i = 1 := by simpa [data,W,stretch,scale] using hi
  have hh : Red A (data W i) (data U i) := hu _ _ _ (by unfold wt; omega)
  rw [hi'] at hh
  exact (hh.unique (Red.one _)).trans_ne one_ne_zero

end J2.TwoTwentyFive.Full
