module

public import J2.ClockReduction.Flat

/-! # Exact restriction of signed root identities to one residue class -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {A ι : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    {s : Finset ι} {x : ι → A} {w : ι → ℤ} {V : Polynomial A} {c : A}
    {a b : ResidueField A}

abbrev red (x : ι → A) := residue A ∘ x

omit [IsDomain A] in
theorem separated (x : ι → A) (s : Finset ι) (a : ResidueField A) :
    IsCoprime (sites (s \ fibre s (red x) a) x) (sites (fibre s (red x) a) x) := by
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  rw [Finset.mem_sdiff] at hi
  apply isCoprime_X_sub_C_of_isUnit_sub
  rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
  exact fun he => hi.2 (mem_fibre.mpr ⟨hi.1,he.trans (mem_fibre.mp hj).2⟩)

/-- Restrict the signed identity to a fibre. The new factor is computed
over the local ring since every cross-fibre difference is a unit. -/
theorem Signed.restrict (h : Signed s x w c V) (hi : Set.InjOn x s)
    (hb : V.map (residue A) = C b) (bn : b ≠ 0) (ha : a ∈ s.image (red x)) :
    let t := fibre s (red x) a
    ∃ U : Polynomial A, U.natDegree < t.card ∧ Signed t x w c U ∧
      ((∑ i ∈ t, w i : ℤ) : A) = c*U.coeff (t.card-1) ∧
      sites t (red x) ∣ U.map (residue A)*sites (s \ t) (red x) - C b ∧
      (U.map (residue A)).eval a ≠ 0 := by
  let t := fibre s (red x) a
  have hs : t ⊆ s := fibre_sub _ _ _
  obtain ⟨i,hi',he⟩ := Finset.mem_image.mp ha
  have ht : i ∈ t := mem_fibre.mpr ⟨hi',he⟩
  obtain ⟨G,H,hg⟩ := separated x s a
  let U := (V*G) %ₘ sites t x
  have hu : U.natDegree < t.card := by
    have hh : sites t x ≠ 1 := by
      intro e
      have hh := sites_eval x ht
      simp [e] at hh
    simpa only [sites_degree] using natDegree_modByMonic_lt (V*G) (sites_monic t x) hh
  have hd : sites t x ∣ U * sites (s \ t) x - V := by
    refine ⟨-(V*H + ((V*G) /ₘ (sites t x))*sites (s \ t) x),?_⟩
    change G * sites (s \ t) x + H * sites t x = 1 at hg
    rw [show U = _ from modByMonic_eq_sub_mul_div (V*G) (sites t x)]
    linear_combination V*hg
  have ht' : Signed t x w c U := by
    intro j hj
    have he := eval_dvd (x := x j) hd
    rw [sites_eval x hj,zero_dvd_iff,eval_sub,eval_mul,sub_eq_zero] at he
    have hn : (sites (s \ t) x).eval (x j) ≠ 0 := by
      rw [sites,eval_prod]
      refine Finset.prod_ne_zero_iff.mpr (fun k hk => ?_)
      rw [eval_sub,eval_X,eval_C,sub_ne_zero]
      rw [Finset.mem_sdiff] at hk
      exact fun hjk => hk.2 ((hi (hs hj) hk.1 hjk) ▸ hj)
    apply mul_right_cancel₀ hn
    rw [mul_assoc,mul_assoc c,he,← gap_subset x hs hj,h _ (hs hj)]
  have hp : sites t (red x) ∣ U.map (residue A)*sites (s \ t) (red x) - C b := by
    simpa only [sites_map,Polynomial.map_mul,Polynomial.map_sub,hb,red] using
      Polynomial.map_dvd (residue A) hd
  refine ⟨U,hu,ht',ht'.sum (hi.mono hs) hu,hp,?_⟩
  have hf := eval_dvd (x := red x i) hp
  rw [sites_eval (red x) ht,zero_dvd_iff,eval_sub,eval_mul,eval_C,sub_eq_zero,he] at hf
  exact left_ne_zero_of_mul (hf.trans_ne bn)

end J2.ClockReduction
