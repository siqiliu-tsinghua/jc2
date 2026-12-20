module

public import J2.Fourteen392.JetScale
public import J2.Good.Horner
public import J2.Good.Family
public import J2.Orbit360.Small

/-! # 两处线性方程的模二十九特化 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good IsLocalRing Orbit360
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {A S B : K[X]} {a z t d h η J s j₀ j₁ z₀ z₁ : K} {g k M w : ℕ → K}
    {A₀ S₀ : Polynomial (ResidueField O)} {a₀ z' t₀ d₀ h₀ η₀ J₀ : ResidueField O}
    {g₀ k₀ M₀ w₀ : ℕ → ResidueField O}

theorem nz29 [CharP K 29] (n : ℕ) [n.AtLeastTwo] (h : ¬ 29 ∣ n) : (OfNat.ofNat n:K) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 29]
  exact h

theorem angleJ_ne [CharP K 29] (hz : angle z = 0) : angleJ z ≠ 0 := by
  intro hj
  have hp : (29:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 29
  unfold angle at hz
  unfold angleJ at hj
  apply one_ne_zero (α := K)
  linear_combination (3*z^2+22*z+22)*hz+(15*z^3+6*z^2+19*z+10)*hj-
    (24384*z^6+56512*z^5+214374*z^4+313352*z^3+308693*z^2+327666*z+114635)*hp

local macro "jet_red" : tactic =>
  `(tactic| (repeat' first
      | assumption
      | apply Red.add
      | apply Red.sub
      | apply Red.mul
      | apply Red.pow
      | apply Red.neg
      | apply Red.zero
      | apply Red.one
      | apply Red.ofNat))

theorem angleJ_red (hz : Red O z z') : Red O (angleJ z) (angleJ z') := by
  unfold angleJ
  jet_red

theorem wLaw_red (hz : Red O z z') (ht : Red O t t₀)
    (hg : ∀ n, Red O (g n) (g₀ n)) (n : ℕ) (hn : n ≤ 1) :
    Red O (wLaw z t g n) (wLaw z' t₀ g₀ n) := by
  have := hg 1
  interval_cases n <;> simp only [wLaw] <;> jet_red

set_option maxHeartbeats 1500000 in
theorem uLaw_red (hz : Red O z z') (ht : Red O t t₀) (hd : Red O d d₀)
    (hg : ∀ n, Red O (g n) (g₀ n)) (hw : ∀ n, Red O (w n) (w₀ n))
    (n : ℕ) (hn : n ≤ 4) :
    Red O (uLaw z t g w d n) (uLaw z' t₀ g₀ w₀ d₀ n) := by
  have h₁ := hg 1
  have h₂ := hg 2
  have h₃ := hg 3
  have h₄ := hg 4
  have hw₂ := hw 2
  have hw₃ := hw 3
  have hw₄ := hw 4
  interval_cases n <;> simp only [uLaw] <;> jet_red

theorem headAt_red (ha : Red O a a₀) (hA : RedPoly O A A₀) :
    RedPoly O (headAt A a) (headAt A₀ a₀) :=
  ((RedPoly.var O).add (((Red.ofNat O 2).mul ha).sub (Red.one O)).const).pow 4 |>.mul
    (hA.comp ((RedPoly.var O).add ha.const))

theorem turnAt_red (ha : Red O a a₀) (hA : RedPoly O A A₀) (hS : RedPoly O S S₀) :
    RedPoly O (turnAt A S a) (turnAt A₀ S₀ a₀) :=
  (((RedPoly.var O).add (((Red.ofNat O 2).mul ha).sub (Red.one O)).const).pow 2 |>.mul
    (hA.comp ((RedPoly.var O).add ha.const))).mul (hS.comp ((RedPoly.var O).add ha.const))

theorem swing_red (hA : RedPoly O A A₀) (hS : RedPoly O S S₀) :
    RedPoly O (swing A S) (swing A₀ S₀) :=
  ((RedPoly.ofNat O 3).mul hA).mul ((((RedPoly.var O).mul hA).mul hS.deriv).sub
    ((((RedPoly.ofNat O 10).mul hA).add
      (((RedPoly.ofNat O 3).mul (RedPoly.var O)).mul hA.deriv)).mul hS))

variable [CharP (ResidueField O) 29]

theorem reduce_quartic (O : ValuationSubring K) [CharP (ResidueField O) 29] (hz : angle z = 0) :
    ∃ t, Red O z t ∧ angle t = 0 := by
  have hr : Check.Horner.val z [8,16,15,4,2] = 0 := by
    norm_num [Check.Horner.val]
    unfold angle at hz
    linear_combination hz
  obtain ⟨t,ht,he⟩ := Check.Horner.reduce_root (A := O) hr
    (by norm_num [Check.Horner.val]; exact nz29 2 (by decide))
  refine ⟨t,ht,?_⟩
  norm_num [Check.Horner.val] at he
  unfold angle
  linear_combination he

theorem LinearJet.red_angle (hs : LinearJet z J t d g w k) (O : ValuationSubring K)
    [CharP (ResidueField O) 29] :
    ∃ z' J₀, Red O z z' ∧ angle z' = 0 ∧ Red O J J₀ ∧ J₀ ≠ 0 := by
  obtain ⟨z',hz,he⟩ := reduce_quartic O hs.root
  have hn : (160:ResidueField O) ≠ 0 := nz29 160 (by decide)
  exact ⟨z',_,hz,he,(angleJ_red hz).divide (Red.ofNat O 160) hn J hs.last,
    div_ne_zero (angleJ_ne he) hn⟩

theorem LinearJet.reduce (hs : LinearJet z J t d g w k)
    (hz : Red O z z') (he : angle z' = 0) (hj : Red O J J₀) (ht : Red O t t₀)
    (hd : Red O d d₀) (hg : ∀ n, Red O (g n) (g₀ n)) (hw : ∀ n, Red O (w n) (w₀ n)) :
    ∃ k₀, LinearJet z' J₀ t₀ d₀ g₀ w₀ k₀ ∧ ∀ n ≤ 4, Red O (k n) (k₀ n) := by
  have hn (n : ℕ) (hn : n ≤ 4) : (uDiv n:ResidueField O) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ 29]
    interval_cases n <;> decide
  refine ⟨fun n => uLaw z' t₀ g₀ w₀ d₀ n/uDiv n,⟨he,
    ((Red.ofNat O 160).mul hj).eq (angleJ_red hz) hs.last,fun n hn => ?_,fun n h' => ?_⟩,
    fun n h' => ?_⟩
  · exact ((Red.nat O (wDiv n)).mul (hw n)).eq (wLaw_red hz ht hg n hn) (hs.first n hn)
  · exact mul_div_cancel₀ _ (hn n h')
  exact (uLaw_red hz ht hd hg hw n h').divide (Red.nat O _) (hn n h') _ (hs.ratio n h')

theorem AtRoot.reduce (hs : AtRoot A S a z J t d k)
    (hz : Red O z z') (he : angle z' = 0) (hj : Red O J J₀) (ht : Red O t t₀)
    (hd : Red O d d₀) (ha : Red O a a₀) (hA : RedPoly O A A₀) (hS : RedPoly O S S₀) :
    ∃ k₀, AtRoot A₀ S₀ a₀ z' J₀ t₀ d₀ k₀ ∧ ∀ n ≤ 4, Red O (k n) (k₀ n) :=
  LinearJet.reduce hs hz he hj ht hd (headAt_red ha hA).coeff
    (swing_red (headAt_red ha hA) (turnAt_red ha hA hS)).coeff

end J2.Fourteen392
