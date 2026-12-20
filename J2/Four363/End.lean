module

public import J2.Four363.Moments
public import J2.Path.Apply

/-! # Exclusion of one or two quadruple points of type three to eleven -/

@[expose] public section
noncomputable section
namespace J2.Four363
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}

variable [IsAlgClosed K]
open MomentOrder

theorem pair_control (h : Face 3 11 3 2 9 P Q f J)
    (hw : RatioMoment.Control (P^3) (Q^1) 81 27 33) (h₀ : f.rootMultiplicity 0 = 1)
    (hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4)
    (ha : f.rootMultiplicity a = 4) (hb : f.rootMultiplicity b = 4) (hab : a ≠ b) : False := by
  have ha' : a ≠ 0 := by rintro rfl; omega
  have hb' : b ≠ 0 := by rintro rfl; omega
  have he := three_exact h.monic h.degree ha' hb' hab h₀ ha hb
  rw [pow_one] at he
  obtain ⟨S,hS⟩ := h.clock
  have hn := clock hS h.degree ha' hb' hab he
  have ht : group f 4 = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_group (by decide : 0 < 4)]
      exact ⟨ha,hb⟩
    have hg := group_lt (k := 4) h.monic.ne_zero (z := 0) (by omega) (by omega)
    rw [h.degree] at hg
    rw [Finset.card_pair hab]
    omega
  obtain ⟨v,hs,hw⟩ := moments_control h hw h₀ hm (g := (X-C a)^2*(X-C b)^2) (by compute_degree)
  rw [ht,Finset.sum_pair hab] at hs
  have h₁ := read h ha (F := X*(X-C b)^4) (by rw [he];ring)
    (g := (X-C b)^2) (by simp [sub_ne_zero.mpr hab]) (hw a ha)
  have h₂ := read h hb (F := X*(X-C a)^4) (by rw [he];ring)
    (g := (X-C a)^2) (by simp [sub_ne_zero.mpr hab.symm]) (v := v b)
    (by rw [mul_comm ((X-C b)^2)]; exact hw b hb)
  simp only [eval_mul,eval_X,eval_pow,eval_sub,eval_C] at h₁ h₂
  rw [show v b = -v a by linear_combination hs] at h₂
  apply mul_ne_zero (show (16:K)*J*(a-b)^10 ≠ 0 from mul_ne_zero
    (mul_ne_zero (by norm_num) h.jn) (pow_ne_zero _ (sub_ne_zero.mpr hab))) hn
  linear_combination b^4*h₁ + a^4*h₂

theorem pair (h : Data 3 11 3 2 9 4 P Q R f J) (h₀ : f.rootMultiplicity 0 = 1)
    (hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4)
    (ha : f.rootMultiplicity a = 4) (hb : f.rootMultiplicity b = 4) (hab : a ≠ b) : False := by
  exact pair_control h.toFace (data_control h) h₀ hm ha hb hab

theorem exclude_control {m : ℕ} (g : Branch P Q H z m 3 11 24 9 3 1 3 2 4)
    (h : Face 3 11 3 2 9 U V (GD.unitLeading (col H)) J)
    (hw : RatioMoment.Control (U^3) (V^1) 81 27 33) : False := by
  let f := GD.unitLeading (col H)
  obtain ⟨a,_,ha,_⟩ := Cover.orbit g
  have ha' : f.rootMultiplicity a = 4 := ha a rfl
  have h₀ : f.rootMultiplicity 0 = 1 := by
    obtain ⟨hs,he⟩ := Cover.positive_zero g
    unfold f; omega
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hc := g.corners ho hz
  have ht := g.column_positions ho
  have hm (t : K) : f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4 := by
    by_cases he : t = 0
    · rw [he,h₀]; decide
    rw [show f.rootMultiplicity t = _ from ht.order he]
    by_cases hu : 0 < L.rootMultiplicity (t^1)
    · have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ht.ne).mpr hu,rfl⟩
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp (show ((Sieve.Edge.mk 24 9 3 1 3 2 4).corners 3 11).all
          (fun t => t.2.all fun j => decide (j ≤ 1 ∨ j = 4)) = true by decide +kernel) _ hc) _ hh)
    omega
  by_cases hb : ∃ b : K, a ≠ b ∧ f.rootMultiplicity b = 4
  · obtain ⟨b,hab,hb⟩ := hb
    exact pair_control h hw h₀ hm ha' hb hab
  have ht' : group f 4 = {a} := by
    ext b
    rw [mem_group (by decide),Finset.mem_singleton]
    exact ⟨fun he => Classical.byContradiction fun hn => hb ⟨_,Ne.symm hn,he⟩,
      fun he => he.symm ▸ ha'⟩
  obtain ⟨v,hs,hw⟩ := moments_control h hw h₀ hm (g := (X-C a)^2*1) (by compute_degree; decide)
  rw [ht',Finset.sum_singleton] at hs
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero a
  rw [ha'] at hF
  have hh := read h ha' hF (g := 1) (by simp) (hw a ha')
  norm_num [hs,h.jn] at hh

theorem exclude (g : Branch P Q H z 33 3 11 24 9 3 1 3 2 4) : False := by
  obtain ⟨P,Q,R,J,h,_,_⟩ := Cover.full g (γ := 4) rfl rfl
  exact exclude_control g h.toFace (data_control h)

end J2.Four363
