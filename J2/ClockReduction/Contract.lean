module

public import J2.ClockReduction.Prime

/-! # Only one contraction is needed inside each reduction fibre -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {A ι : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    {s : Finset ι} {x y : ι → A} {w : ι → ℤ} {V : Polynomial A}
    {c a d : A} {b : ResidueField A} {p : ℕ}

theorem Signed.contract (h : Signed s x w c V) (hs : s.Nonempty)
    (ha : ∀ i ∈ s, x i = a+d*y i) (hd : d ≠ 0) (hz : residue A d = 0)
    (ht : (V.map (residue A)).eval (residue A a) ≠ 0) :
    ∃ (r : A) (U : Polynomial A), c = d^(s.card-1)*r ∧ Signed s y w r U ∧
      U.map (residue A) = C ((V.map (residue A)).eval (residue A a)) := by
  let U := V.comp (C a+C d*X)
  have hu : U.map (residue A) = C ((V.map (residue A)).eval (residue A a)) := by
    simp [U,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,hz,comp_C]
  have he (i : ι) (hi : i ∈ s) : d^(s.card-1)*((w i:A)*gap s y i) = c*U.eval (y i) := by
    have h₁ := h i hi
    rw [gap_affine hi x y a d ha,ha i hi,mul_left_comm] at h₁
    simpa only [U,eval_comp,eval_add,eval_mul,eval_C,eval_X] using h₁
  obtain ⟨i,hi⟩ := hs
  have hv : IsUnit (U.eval (y i)) := by
    rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,hu,eval_C]
    exact ht
  obtain ⟨e,he'⟩ := isUnit_iff_exists_inv.mp hv
  have hc : d^(s.card-1) ∣ c := ⟨(w i:A)*gap s y i*e,by rw [← mul_assoc,he i hi,mul_assoc,he',mul_one]⟩
  obtain ⟨r,hr⟩ := hc
  refine ⟨r,U,hr,fun j hj => ?_,hu⟩
  exact mul_left_cancel₀ (pow_ne_zero (s.card-1) hd)
    (by rw [he j hj,hr,mul_assoc])

variable [CharP (ResidueField A) p] [Fact p.Prime]

/-- After one blow-up the points in a fibre are pairwise distinct in the
residue field. A second collision would use a second factor of p. -/
theorem Signed.resolved (h : Signed s x w c V) (hi : Set.InjOn x s)
    (hw : ∀ i ∈ s, (w i).natAbs < p) (hl : s.card ≤ p+1) (hc : c ≠ 0)
    (hp : ∃ t : A, IsUnit t ∧ c = (p:A)*t)
    (ha : ∀ i ∈ s, x i = a+d*y i) (hd : d ≠ 0) (hz : residue A d = 0)
    (ht : (V.map (residue A)).eval (residue A a) ≠ 0) (hs : Spread s (red y)) :
    (∃ r : A, IsUnit r ∧ c = d^(s.card-1)*r) ∧
    Set.InjOn (red y) s ∧ ∃ u, u ≠ 0 ∧ Signed s (red y) w u (C 1) := by
  have h₂ := hs.pair
  have hh : Set.InjOn y s := by
    intro i hi' j hj e
    apply hi hi' hj
    rw [ha i hi',ha j hj,e]
  obtain ⟨r,U,hr,hr',hu⟩ := h.contract (Finset.card_pos.mp (by omega)) ha hd hz ht
  have hn : residue A r ≠ 0 := by
    intro hn
    obtain ⟨t,ht',he⟩ := hp
    obtain ⟨q,_,hq⟩ := hr'.prime hh hu ht hs hl hw
      (right_ne_zero_of_mul (hr.symm.trans_ne hc)) hn
    have hp' := left_ne_zero_of_mul (he.symm.trans_ne hc)
    have hv : t = d^(s.card-1)*q := by
      apply mul_left_cancel₀ hp'
      rw [← he,hr,hq,mul_left_comm]
    rw [← residue_ne_zero_iff_isUnit,hv,map_mul,map_pow,hz,zero_pow (by omega : s.card-1 ≠ 0),
      zero_mul] at ht'
    exact ht' rfl
  have hv := hr'.map (residue A)
  rw [hu] at hv
  refine ⟨⟨r,(residue_ne_zero_iff_isUnit _).mp hn,hr⟩,hv.injective hn ht,
    _,mul_ne_zero hn ht,fun i hi => ?_⟩
  simpa only [eval_C,mul_one,red] using hv i hi

end J2.ClockReduction
