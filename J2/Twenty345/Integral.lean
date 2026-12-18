module

public import J2.Twenty345.Patch

/-! # Integral interpolation of a chosen root above one residue class -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι R : Type*} [CommRing R] [IsDomain R] {s : Finset ι} {x : ι → R}

theorem sites_of_vanish {f : R[X]} (hi : Set.InjOn x s)
    (hh : ∀ i ∈ s, f.eval (x i) = 0) : sites s x ∣ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [sites]
  | @insert a s ha ih =>
    obtain ⟨g,hg⟩ := (dvd_iff_isRoot.mpr (hh a (Finset.mem_insert_self ..)) :
      X-C (x a) ∣ f)
    rw [sites_insert _ ha,hg]
    apply mul_dvd_mul_left
    have hs : s ⊆ insert a s := Finset.subset_insert _ _
    apply ih (hi.mono hs)
    intro i h
    have he := hh i (hs h)
    rw [hg,eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr
      (fun e => ha ((hi (hs h) (Finset.mem_insert_self ..) e) ▸ h)))

variable [IsLocalRing R] {n : ℕ} {a b z : ResidueField R}

omit [IsDomain R] in
theorem root_dvd {u v d : R} (hn : (n : ResidueField R) ≠ 0)
    (hu : residue R u = a) (hv : residue R v = a) (ha : a ≠ 0) (hd : d ∣ u^n-v^n) :
    d ∣ u-v := by
  rw [← geom_sum₂_mul] at hd
  have h : IsUnit (∑ j ∈ Finset.range n, u^j*v^(n-1-j)) := by
    rw [← residue_ne_zero_iff_isUnit,map_sum]
    simp only [map_mul,map_pow,hu,hv]
    rw [geom_sum₂_self]
    exact mul_ne_zero hn (pow_ne_zero _ ha)
  exact hd.trans (associated_unit_mul_left _ _ h).dvd

/-- All the chosen values have the same nonzero residue. Each new divided
difference is integral since the derivative of the power map is a unit. -/
theorem integral_interpolation (hi : Set.InjOn x s) (hz : ∀ i ∈ s, residue R (x i) = z)
    {P Q : R[X]} {v : ι → R} (hv : ∀ i ∈ s, residue R (v i) = a)
    (ha : a ≠ 0) (hn : (n : ResidueField R) ≠ 0)
    (hp : ∀ i ∈ s, IsUnit (P.eval (x i)))
    (he : ∀ i ∈ s, v i^n * P.eval (x i) = Q.eval (x i)) :
    ∃ f : R[X], ∀ i ∈ s, f.eval (x i) = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s h ih =>
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    have hi' := Finset.mem_insert_self i s
    obtain ⟨f,hf⟩ := ih (hi.mono hs) (fun j hj => hz j (hs hj))
      (fun j hj => hv j (hs hj)) (fun j hj => hp j (hs hj)) (fun j hj => he j (hs hj))
    by_cases hk : s.Nonempty
    · obtain ⟨j,hj⟩ := hk
      have hu : residue R (f.eval (x i)) = a := by
        rw [← hv j (hs hj),← hf j hj,← eval_map_apply,← eval_map_apply,hz i hi',hz j (hs hj)]
      have hd : sites s x ∣ Q-f^n*P := by
        apply sites_of_vanish (hi.mono hs)
        intro j hj
        rw [eval_sub,eval_mul,eval_pow,hf j hj,he j (hs hj),sub_self]
      have hd' := eval_dvd (x := x i) hd
      rw [eval_sub,eval_mul,eval_pow,← he i hi',← sub_mul] at hd'
      obtain ⟨r,hr⟩ := root_dvd hn (hv i hi') hu ha
        (hd'.trans (associated_mul_unit_right _ _ (hp i hi')).symm.dvd)
      refine ⟨f + sites s x * C r,fun k hk => ?_⟩
      rw [eval_add,eval_mul,eval_C]
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact (sub_eq_iff_eq_add'.mp hr).symm
      rw [sites_eval x hk,hf k hk,zero_mul,add_zero]
    rw [Finset.not_nonempty_iff_eq_empty.mp hk] at *
    exact ⟨C (v i),by simp⟩

end J2.Twenty345
