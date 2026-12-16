module

public import J2.FiveRows.Seed

/-! # Transporting all five power approximations and the three folded tables -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Poles Cluster Fold FoldPlane Sixteen

variable {K : Type*} [Field K]
    {P Q H U V G W R T E : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

open FiveTable

theorem translate_read (h : Agree 40 U P) (hk : k ≤ 6) (m : ℕ) :
    read 32 U k m = read 32 P k m := by
  unfold Fold.read
  split
  · exact h.entry_eq (by omega) _
  rfl

structure RootMoment (F S : Series K) (b : K) (n : ℕ) : Prop where
  base : S 0 0 = b^n
  sparse : ∀ k m, S k m ≠ 0 → k ≤ n ∧ m ≤ 6*k ∧ 5*k ≤ 4*n+4+m
  log : ∀ k m, 6*k < precision n+m →
    Fold.row S F (coeffs (logWeight 8 n)) k m = 0

theorem RootMoment.low {F S : Series K} (h : RootMoment F S b n) : FoldPlane.Moment F S b n :=
  ⟨h.base,fun k m he => ⟨(h.sparse k m he).1,(h.sparse k m he).2.1⟩,
    fun k m _ _ ht => h.log k m ht⟩

theorem read_cap (hl : Level (dir 1 1) P (a+d))
    (hn : read a P k m ≠ 0) : k ≤ d ∧ m ≤ 6*k ∧ 5*k ≤ a+m := by
  have ht := of_read hn
  unfold At at ht
  exact ⟨le_of_not_gt fun hg => hn (off hl hg),by omega,by omega⟩

theorem root_moment [CharZero K] [IsAlgClosed K] (h : Fifth P Q R H f L J b)
    (hl : Level (dir 1 1) P 40) (hu : Agree 40 U P) (hp : Lower 32 U)
    (hn : 0 < n) (hn' : n ≤ 5) : ∃ S, RootMoment (read 32 U) S (-b) n := by
  obtain ⟨S,hs,ht,hb,hd⟩ := h.lift hl (by decide) hn
  have hv : border U ≠ 0 := by
    have he := coeffX_eq hu (by decide : 0 < 40)
    rw [coeffX_zero,coeffX_zero] at he
    exact (he.trans h.first).trans_ne (pow_ne_zero _ h.monic.ne_zero)
  have he : x K^(precision n) ∣ y K^32*U^n-S^8 := by
    have hh : Agree (precision n) (U^n) (P^n) :=
      (hu.pow n).weaken (by unfold precision; omega)
    exact (((Agree.refl _).mul hh).trans hd)
  rw [show 5*n+4 = 4*n+4+n by omega] at ht
  refine ⟨read (4*n+4) S,?_,fun k m hn => read_cap ht hn,?_⟩
  · rw [(show At (4*n+4) 0 0 0 (4*n+4) by constructor <;> omega).read_eq,
      TwoTwentyFive.Full.base hs]
  exact fun _ _ hm => log_zero (s := 8) (n := n) hb hp hv he hm

theorem translated_seed [CharZero K] (h : Fifth P Q R H f L J b) (hu : Agree 40 U P) :
    ∀ k, read 32 U k 0 = (seed (-b) L^2).coeff k := by
  intro k
  rw [← (seed_row h).2.2]
  by_cases hk : k ≤ 6
  · exact translate_read hu hk _
  unfold Fold.read
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem tab_border (P : Plane K) (k : ℕ) : (border P).coeff k = tab P k 0 :=
  border_coeff _ _

theorem tab_fold (hl : Level (dir 1 1) P (a+d)) :
    ∃ F, tab F = read a P ∧ Width F d := by
  have ht : tab (pack d (6*d) (read a P)) = read a P := by
    apply tab_pack
    intro k m hn
    have := read_cap hl hn
    omega
  refine ⟨_,ht,?_⟩
  intro k m hk
  rw [ht,off hl hk]

theorem tab_third (h : Companion P Q W b J) :
    ∃ D, tab D = companion W ∧ Width D 18 := by
  have hv (k m : ℕ) (hn : companion W k m ≠ 0) : k ≤ 18 ∧ m ≤ 138 := by
    have hh := read_cap (a := 96) (d := 24) h.cap hn
    omega
  have ht := tab_pack hv
  refine ⟨_,ht,?_⟩
  intro k m hk
  rw [ht]
  exact not_ne_iff.mp fun hn => hk.not_ge (hv k m hn).1

end J2.FiveRows
