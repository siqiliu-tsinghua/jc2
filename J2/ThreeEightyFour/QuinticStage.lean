module

public import J2.ThreeEightyFour.QuinticMask
import J2.GD.Jet.Support

/-! # A nonzero homogeneous variation must occur by the ninth row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K] in
theorem Root.sparse (ht : Root b P T) (hb : b ≤ 2) (hp : entry P 0 0 = 1)
    (hs : ∀ i, ¬ 3 ∣ i → (border P).coeff i = 0) :
    ∀ i, ¬ 3 ∣ i → (border T).coeff i = 0 := by
  have hj : GD.Jet b 5 (depth b 0) (border P) (border T) :=
    ⟨by decide,(origin P).trans hp,(origin T).trans ht.unit,ht.initial⟩
  intro i hi
  by_cases hn : i < depth b 0
  · exact hj.spacing hs i hn hi
  · have hd := ht.degree 0
    rw [coeffX_zero] at hd
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by unfold depth at hn; omega))

theorem Board.profile (h : Board P Q J) (ht : Root 1 P T) (hu : Root 2 P U) :
    Profile (border P) (border Q) (border T) (border U) := by
  obtain ⟨R,hr⟩ := h.seed
  obtain ⟨hf,hg⟩ := hr.spacing
  refine ⟨hr.left.le,hr.right.le,?_,?_,?_,?_,ht.top,hu.top,hf,hg,
    ht.sparse (by decide) h.p hf,hu.sparse (by decide) h.p hf,hr.pair.congr,?_,hu.initial,?_⟩
  · simpa using ht.degree 0
  · simpa using hu.degree 0
  · rw [border_coeff]; exact h.p
  · rw [border_coeff]; exact h.q
  · simpa only [pow_one,show depth 1 0 = 6 by decide] using ht.initial
  · left
    intro he
    have hd := hr.left
    rw [he,natDegree_one] at hd
    contradiction

omit [IsAlgClosed K] in
theorem Board.layer (h : Board P Q J) (ht : Root 1 P T) (hu : Root 2 P U)
    (hp : OddGap P n) (hq : OddGap Q n) (ho : n%2 = 1)
    (hn : coeffX P n ≠ 0 ∨ coeffX Q n ≠ 0) :
    Layer n (border P) (border Q) (border T) (border U)
      (coeffX P n) (coeffX Q n) (coeffX T n) (coeffX U n) := by
  refine ⟨Slots.range h.sp _,Slots.range h.sq _,ht.degree _,hu.degree _,?_,?_,
    h.variation_zero hp hq ho,?_,?_,hn.imp_right Or.inl⟩
  · rintro rfl
    rw [coeffX_coeff,h.cleanP]
  · rintro rfl
    rw [coeffX_coeff,h.cleanQ]
  · simpa using ht.layer (by decide) hp ho
  · simpa using hu.layer (by decide) hp ho

/-- It suffices to exclude a single nonzero linear variation. -/
theorem Board.finish (h : Board P Q J)
    (stop : ∀ {n : ℕ} {f G t u p q r s : K[X]}, n%2 = 1 → n ≤ 9 →
      Profile f G t u → Layer n f G t u p q r s → False) : False := by
  obtain ⟨T,ht⟩ := h.roots 1 (by decide) (by decide)
  obtain ⟨U,hu⟩ := h.roots 2 (by decide) (by decide)
  have h₀ := h.profile ht hu
  have hz (n : ℕ) (hn : n ≤ 9) (ho : n%2 = 1) :
      coeffX P n = 0 ∧ coeffX Q n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hp : OddGap P n := fun i hi he => (ih i hi (by omega) he).1
      have hq : OddGap Q n := fun i hi he => (ih i hi (by omega) he).2
      by_contra! hx
      apply stop ho hn h₀ (h.layer ht hu hp hq ho ?_)
      exact or_iff_not_imp_left.mpr (fun he => hx (not_not.mp he))
  apply h.anchor
  · rw [← coeffX_coeff,(hz 3 (by decide) (by decide)).1,coeff_zero]
  · rw [← coeffX_coeff,(hz 9 (by decide) (by decide)).1,coeff_zero]

end J2.ThreeEightyFour.Quintic
