module

public import J2.ThreeEightyNine.EightThree
public import J2.ThreeEightyNine.EightValues
import J2.ClockReduction.Input

/-! # The three coupled angle laws and the twenty-two sites of the positive clock -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors ClockReduction

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical
open Eight351.Reduction
open TwoFiftyFive.Triple (num)

omit [CharZero K] [IsAlgClosed K] in
theorem shared {t : Finset K} {v : K → K} (ht : t.card = 3)
    (hv : ∀ i ∈ t, v i ≠ 0) (h₀ : ∑ i ∈ t, v i = 0) (h₁ : ∑ i ∈ t, i*v i = 0) :
    ∃ q ≠ (0:K), ∀ i ∈ t, gap t id i * v i = q := by
  obtain ⟨z,w,u,hzw,hzu,hwu,rfl⟩ := Finset.card_eq_three.mp ht
  simp [hzw,hzu,hwu,← add_assoc] at h₀ h₁
  refine ⟨(z-w)*(z-u)*v z,mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hzw)
    (sub_ne_zero.mpr hzu)) (hv z (by simp)),?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi <;> subst i
  · simp [gap,hzw,hzu,hwu]
  · rw [gap,Finset.erase_insert_of_ne hzw]
    simp [hzu,hwu]
    linear_combination -(z-w)*(h₁-u*h₀)
  rw [gap,Finset.erase_insert_of_ne hzu,Finset.erase_insert_of_ne hwu]
  simp [hzw]
  linear_combination -(z-u)*(h₁-w*h₀)

theorem Three.common (g : Three P Q R T f J p n) :
    ∃ q ≠ (0:K), ∀ i ∈ group f 8, ∃ v, v ≠ 0 ∧ Octuple.Signal P Q i v ∧
      Eightfold.Angle.Law (3*J) (amplitude f 8 i) v ∧ gap (group f 8) id i*v = q := by
  obtain ⟨v,hv,h₀,h₁⟩ := g.toBoard.values g.base g.low g.rows g.first_zero g.second_zero
  obtain ⟨q,hq,he⟩ := shared g.sites (v:=v) (fun i hi => (hv i hi).1) h₀ h₁
  exact ⟨q,hq,fun i hi => ⟨v i,(hv i hi).1,(hv i hi).2.1,(hv i hi).2.2,he i hi⟩⟩

theorem Three.positive (g : Three P Q R T f J p n) :
    ∃ (s : Finset K) (m : K → ℕ) (r : K), r ≠ 0 ∧ s.card = 22 ∧ Each s m ∧
      num s m 0 = 10 ∧ num s m 1 = 9 ∧ fibre s m 8 = group f 8 ∧
      f = ∏ i ∈ s, (X-C i)^m i ∧ Signed s id (sign m) r (C 1) ∧ Balanced s id m := by
  obtain ⟨q,hq,hv⟩ := g.common
  obtain ⟨S,hS⟩ := g.clock
  have hsd : 1 < S.natDegree := by
    have he : group f 8 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 3) (g.sites.ge.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,r,hr,he,hs,ht,hf,hw⟩ := clock_input hS g.monic (by rw [g.degree]; decide) hsd
  let m := fun i => f.rootMultiplicity i
  have hm : fibre s m 8 = group f 8 := by
    ext i
    rw [mem_fibre,mem_group (by decide : 0 < 8)]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem g.monic.ne_zero).mpr (by omega)),hi⟩⟩
  rw [g.degree] at he ht
  have h₁ : Each s m := by
    intro i _
    unfold m
    have := g.low i
    omega
  have h₂ : num s m 8 = 3 := by rw [num,hm,g.sites]
  have h₃ := h₁.count
  have h₄ := h₁.total
  change ∑ i ∈ s, m i = 33 at ht
  refine ⟨s,m,r,hr,by omega,h₁,by omega,by omega,hm,hf,hw,?_⟩
  apply balanced_of_common (J:=J) hf hm hq
  intro i hi
  obtain ⟨a,_,_,ha,hv⟩ := hv i hi
  exact ⟨a,ha,hv⟩

end J2.ThreeEightyNine.Eights
