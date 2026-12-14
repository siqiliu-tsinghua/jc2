module

public import J2.TwoFifty.Fifth.Sheet

/-! # Specializing the five initial rows at the same place -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold Good IsLocalRing

def seed : ℕ → List ℕ
  | 1 => [1,26]
  | 2 => [1,52,30]
  | 4 => [1,1,86,68]
  | 8 => [1,1,86,68]
  | 10 => [1,54,101,10,43,27,25,59,98]
  | _ => []

def initial (r k : ℕ) := (seed r)[k]?.getD 0
def start (s : Stage) (r k : ℕ) := if Used s r then initial r k else 0

variable {K : Type*} [Field K] {s : Stage} {T : Board K} {r k m : ℕ}
  {A : ValuationSubring K}

theorem cell_first (h : cell s r k 0 = true) : k < (seed r).length := by
  obtain ⟨h₁,h₂⟩ := cell_spec.mp h
  rcases h₁ with rfl|rfl|rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    norm_num [seed,height,power,precision] at * <;> omega

theorem Actual.red_initial [CharZero K] (h : Actual s T) (ht : T 4 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 103 ∧
      ∀ r k, Red A (T r k 0) (start s r k) := by
  obtain ⟨A,hA,hb,hc⟩ := h.angle.reduce ht
  have he (k : ℕ) (hk : k ≤ 3) : Red A (T 4 k 0) (initial 4 k) := by
    interval_cases k
    · rw [h.angle.left]; simpa [initial,seed] using Red.one A
    · rw [ht]; simpa [initial,seed] using Red.one A
    · simpa [initial,seed] using hb
    · simpa [initial,seed] using hc
  have hg : ∀ k ≤ 8, Red A (T 10 k 0) (initial 10 k) :=
    h.angle.toHead.reduce (p := 103) (n := 8) (by decide) (by decide) (by decide)
      (f := initial 4) (g := initial 10) (by
        intro i hi
        rcases le_or_gt i 3 with hh|hh
        · exact he i hh
        rw [h.angle.width _ hh,initial,List.getElem?_eq_none (by change 4 ≤ i; omega)]
        simp [Red.zero]) rfl (by decide +kernel)
  have hr (i : ℕ) (hi : Root s i) (n : ℕ) (hn : n ≤ 8)
      (hq : 6*n < precision (power i)) (hd : initial i 0 = 1)
      (hcheck : testHead 103 10 (power i) (initial 10) (initial i) n = true) :
      ∀ k ≤ n, Red A (T i k 0) (initial i k) := by
    have hh := log_head (k := n) (r := power i) (s := 10)
      (h.base i (.inr (.inr hi))) (h.base 10 (.inr (.inl rfl))) (fun j hj =>
        h.moment i hi j 0 (by omega) (by omega))
    exact hh.reduce (p := 103) (n := n) (by decide) (by omega) le_rfl
      (f := initial 10) (g := initial i) (fun j hj => hg j (by omega)) hd hcheck
  refine ⟨A,hA,fun i k => ?_⟩
  by_cases hi : Used s i
  · rw [start,ite_eq_left hi]
    rcases lt_or_ge k (seed i).length with hk|hk
    · rcases hi with rfl|rfl|hi
      · exact he k (by change k < 4 at hk; omega)
      · exact hg k (by change k < 9 at hk; omega)
      rcases hi with rfl|⟨rfl,h'⟩|⟨rfl,h'⟩
      · exact hr 2 (.inl rfl) 2 (by decide) (by decide) rfl (by decide +kernel) k
          (by change k < 3 at hk; omega)
      · exact hr 1 (.inr (.inl ⟨rfl,h'⟩)) 1 (by decide) (by decide) rfl (by decide +kernel) k
          (by change k < 2 at hk; omega)
      · exact hr 8 (.inr (.inr ⟨rfl,h'⟩)) 3 (by decide) (by decide) rfl (by decide +kernel) k
          (by change k < 4 at hk; omega)
    have hz : T i k 0 = 0 := by
      by_contra hn
      exact (cell_first (h.sparse _ _ _ (by omega) hn)).not_ge hk
    rw [hz,initial,List.getElem?_eq_none hk]
    simp [Red.zero]
  have hz : T i k 0 = 0 := by
    by_contra hn
    exact hi (cell_spec.mp (h.sparse _ _ _ (by omega) hn)).1
  simp [hz,start,hi,Red.zero]

abbrev Slot (s : Stage) := Fin 11 × Fin 10 × Fin s.limit

def wt (i : Slot s) := i.2.2.val+1
def data (T : Board K) (i : Slot s) := T i.1.val i.2.1.val (wt i)

structure Reduced (s : Stage) (T : Board K) : Prop extends Rows s s.limit T where
  corner : ∀ r k, T r k 0 = start s r k
  alive : ∃ i : Slot s, data T i ≠ 0

theorem Rows.red {U : Board (ResidueField A)} (h : Rows s s.limit T)
    (ht : ∀ r k m, m ≤ s.limit → Red A (T r k m) (U r k m)) : Rows s s.limit U := by
  refine ⟨?_,?_,?_⟩
  · intro r k m hm hn
    exact h.sparse r k m hm ((ht _ _ _ hm).ne hn)
  · intro k m hm hk
    apply row_reduce _ _ (h.jac k m hm hk)
    all_goals exact fun i j hj => ht _ _ _ (hj.trans hm)
  · intro n hn k m hm hk
    apply row_reduce _ _ (h.moment n hn k m hm hk)
    all_goals exact fun i j hj => ht _ _ _ (hj.trans hm)

theorem Actual.reduce [CharZero K] [IsAlgClosed K] (h : Actual s T) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 103 ∧
      ∃ U : Board (ResidueField A), Reduced s U := by
  obtain ⟨V,hv,hone⟩ := h.normalize
  obtain ⟨A,hA,hg⟩ := hv.red_initial hone
  have size {r k m : ℕ} (hc : cell s r k m = true) : r < 11 ∧ k < 10 := by
    have ⟨hr,hk,_⟩ := cell_spec.mp hc
    unfold Used Root at hr
    omega
  have ha : ∃ i : Slot s, data V i ≠ 0 := by
    obtain ⟨r,k,m,hm,hh,hn⟩ := hv.alive
    obtain ⟨hr,hk⟩ := size (hv.sparse r k m hh hn)
    cases m with
    | zero => omega
    | succ m => exact ⟨(⟨r,hr⟩,⟨k,hk⟩,⟨m,by omega⟩),hn⟩
  obtain ⟨d,_,hd,i,hi⟩ := weighted A (data V) wt (fun i => Nat.succ_pos _) ha
  let W := stretch 1 d V
  have hw : Rows s s.limit W := hv.stretch 1 d
  have h₀ (r k : ℕ) : Red A (W r k 0) (start s r k) := by
    simpa only [W,stretch,scale,one_pow,pow_zero,mul_one] using hg r k
  have hint (r k m : ℕ) (hm : m ≤ s.limit) : W r k m ∈ A := by
    by_cases hn : W r k m = 0
    · rw [hn]; exact zero_mem _
    have hh := size (hw.sparse _ _ _ hm hn)
    cases m with
    | zero => exact (h₀ r k).mem
    | succ m =>
      have he := hd (⟨r,by omega⟩,⟨k,by omega⟩,⟨m,by omega⟩)
      simpa only [W,stretch,scale,data,wt,one_pow,mul_one] using he
  let U : Board (ResidueField A) := fun r k m =>
    if hm : m ≤ s.limit then residue A ⟨W r k m,hint r k m hm⟩ else 0
  have hu (r k m : ℕ) (hm : m ≤ s.limit) : Red A (W r k m) (U r k m) := by
    rw [show U r k m = _ from dite_eq_left hm]
    exact ⟨_,rfl,rfl⟩
  refine ⟨A,hA,U,hw.red hu,fun r k => (hu _ _ _ (Nat.zero_le _)).unique (h₀ r k),i,?_⟩
  have hi' : data W i = 1 := by simpa [data,W,stretch,scale] using hi
  have hh : Red A (data W i) (data U i) := hu _ _ _ (by unfold wt; omega)
  rw [hi'] at hh
  exact (hh.unique (Red.one _)).trans_ne one_ne_zero

end J2.TwoFifty.Fifth
