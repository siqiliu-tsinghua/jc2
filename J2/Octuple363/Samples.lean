module

public import J2.Octuple363.Test

/-! # The low moments and a common proportionality factor -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}

structure Sample (P Q W : Plane K) : Prop where
  low : Bound (inward 4 11) W (-160)
  test : ∀ c : K, Test P Q (MvPolynomial.C c*W)

theorem Sample.scale (h : Sample P Q R) (a : K) : Sample P Q (MvPolynomial.C a*R) :=
  ⟨h.low.C_mul a,fun c => by rw [← mul_assoc,← map_mul]; exact h.test _⟩

theorem Sample.add (h : Sample P Q R) (g : Sample P Q S) : Sample P Q (R+S) :=
  ⟨h.low.add g.low,fun c => by rw [mul_add]; exact (h.test c).add (g.test c)⟩

theorem Board.sample (h : Board P Q b J) (w : Patch P Q R b n (3*n+3))
    (hl : l+3*n = 12) : Sample P Q (x K^l*R) := by
  exact ⟨(((bound_x K _).pow l).mul w.heavy).mono (by norm_num [inward,dir]; omega),
    fun c => h.test w c hl⟩

theorem Patch.vanish (w : Patch P Q R b n (3*n+3)) (hl : l+3*n = 12) (hn : n ≤ 3) :
    entry (x K^l*R) 12 7 = 0 := by
  by_contra he
  have h := (((bound_x K _).pow l).mul w.heavy) _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right] at h
  norm_num [inward,dir] at h
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Sample.read (w : Sample P Q R) (h : Board P Q b J) :
    ∃ M, Cuts M ∧ Early M ∧ ∀ j ≤ 4, ∀ i < 15, (M j).coeff i = entry R i (7-j) := by
  have ht : Test P Q R := by simpa using w.test 1
  obtain ⟨M,hM,he⟩ := ht.read h
  have hv (j n : ℕ) (hj : j ≤ 4) (hn : n ≤ 15)
      (hh : 11*n+4*(7-j) ≤ 170) : X^n ∣ M j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [he j hj i (by omega)]
    by_contra hz
    have := w.low _ (MvPolynomial.mem_support_iff.mpr hz)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  exact ⟨M,hM,⟨hv 0 12 (by decide) (by decide) (by decide),
    hv 1 13 (by decide) (by decide) (by decide),hv 2 13 (by decide) (by decide) (by decide),
    hv 3 14 (by decide) (by decide) (by decide),hv 4 14 (by decide) (by decide) (by decide)⟩,he⟩

theorem Sample.zero (w : Sample P Q R) (h : Board P Q b J) (hv : entry R 12 7 = 0) :
    entry R 13 6 = 0 := by
  obtain ⟨M,hM,hm,he⟩ := w.read h
  have hz := hM.zero hm ((he 0 (by decide) 12 (by decide)).trans hv)
  exact (he 1 (by decide) 13 (by decide)).symm.trans hz

theorem Sample.reduce (w : Sample P Q R) (h : Board P Q b J) (hv : entry R 12 7 ≠ 0)
    (hg : entry R 13 5 = 0) : entry R 14 3 = 0 := by
  obtain ⟨M,hM,hm,he⟩ := w.read h
  exact (he 4 (by decide) 14 (by decide)).symm.trans (hM.high hm
    ((he 0 (by decide) 12 (by decide)).trans_ne hv) ((he 2 (by decide) 13 (by decide)).trans hg))

theorem Sample.ratio (h : Board P Q b J)
    (w : Sample P Q U) (hw : entry U 12 7 = 0) (hu : entry U 13 5 ≠ 0)
    (t : Sample P Q V) (ht : entry V 12 7 ≠ 0)
    (s : Sample P Q R) : entry R 14 3 + (-entry U 14 3 / entry U 13 5)*entry R 13 5 = 0 := by
  have claim (W : Plane K) (p : Sample P Q W) (hv : entry W 12 7 ≠ 0) :
      entry W 14 3 + (-entry U 14 3 / entry U 13 5)*entry W 13 5 = 0 := by
    have hr := (p.add (w.scale (-entry W 13 5 / entry U 13 5))).reduce h
      (by rwa [entry_add,entry_scale,hw,mul_zero,add_zero]) (by
        rw [entry_add,entry_scale,div_mul_cancel₀ _ hu,add_neg_cancel])
    rw [entry_add,entry_scale] at hr
    linear_combination hr
  by_cases hv : entry R 12 7 ≠ 0
  · exact claim _ s hv
  push Not at hv
  have hr := claim _ (t.add s) (by rwa [entry_add,hv,add_zero])
  rw [entry_add,entry_add] at hr
  linear_combination hr - claim _ t ht

end J2.Octuple363
