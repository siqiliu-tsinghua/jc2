module

public import J2.TripleTwenty.Clock
public import J2.GD.Triples.Law
public import J2.Opposite.Count
public import J2.Opposite.Masses

/-! # Separating repeated values using the common two vanishing moments -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Polynomial Residue Poles GD GD.Triples

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b c u v z t J l x₁ x₂ x₃ : K} {f L S : K[X]}
open scoped Classical

variable [CharZero K] [IsAlgClosed K]

theorem size (ho : Orbits f L 2 0) (hl : Opposite.masses L = [3,3,3,1]) :
    (rad f).natDegree = 8 := by
  let φ : ℕ → ℕ := fun n => if 0 < n then 1 else 0
  have hh := ho.sum φ (by decide +kernel)
  rw [ho.order_zero,← Opposite.masses_sum L,hl,Finset.sum_congr rfl (show
      ∀ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z) = 1 from
        fun z hz => ite_eq_left ((root_mem ho.full_ne).mp hz))] at hh
  simpa [rad_degree,φ] using hh

omit [IsAlgClosed K] in
theorem reduce (h : Clock 3 4 f S 1) (hf : f.Monic) (hd : f.natDegree = 20)
    (hr : (rad f).natDegree = 8) (he : f = clusters a b c^3 * (X^2-C u)) :
    ∃ L : K[X], ∃ l, L.Monic ∧ L.natDegree = 7 ∧ Relation (clusters a b c) (X^2-C u) L l := by
  have mp : ∀ x : K, (X^2-C x).Monic := fun x => monic_X_pow_sub_C _ (by decide)
  have ha := ((mp a).mul (mp b)).mul (mp c)
  have ht : (clusters a b c*(X^2-C u)).natDegree = 8 := by
    unfold clusters
    rw [ha.natDegree_mul (mp u),((mp a).mul (mp b)).natDegree_mul (mp c),
      (mp a).natDegree_mul (mp b)]
    simp
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  have hr' : clusters a b c*(X^2-C u) = rad f := by
    refine eq_of_monic_of_dvd_of_natDegree_le (rad_monic f) (ha.mul (mp u)) (rad_dvd hh.nz ?_)
      (ht.trans hr.symm).le
    intro w hw
    simp only [IsRoot,he,eval_mul,eval_pow,mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at hw ⊢
    exact hw
  rw [← hr'] at hs
  obtain ⟨L,hL⟩ := hs
  have hm := (ha.mul (mp u)).of_mul_monic_left
    (show (clusters a b c*(X^2-C u)*L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  rw [hL] at hh
  have hp := (ha.mul (mp u)).natDegree_mul hm
  change (clusters a b c*(X^2-C u)*L).natDegree = (clusters a b c*(X^2-C u)).natDegree+_ at hp
  have hdeg := hh.degree (by omega) (by omega)
  rw [he] at hh
  exact ⟨_,_,hm,by omega,relation hh⟩

def tone (a b c u x : K) := (2:K)^6*a^3*(a-u)^2*(a-b)^6*(a-c)^6*x^5

omit [IsAlgClosed K] in
theorem no_repeat (hr : Relation (clusters a b c) (X^2-C u) L l) (hm : L.Monic)
    (hd : L.natDegree = 7) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hx : x₁ ≠ 0) (hs : x₁+x₂+x₃ = 0)
    (ht : a*x₁+b*x₂+c*x₃ = 0) : tone a b c u x₁ ≠ tone b a c u x₂ := by
  intro he
  have hw : (b-c)*x₂ = -((a-c)*x₁) := by linear_combination ht-c*hs
  have hh : (2:K)^6*(a-b)^6*((a-c)*x₁)^5*Certificate.repeated a b c u = 0 := by
    rw [show tone b a c u x₂ = (2:K)^6*b^3*(b-u)^2*(a-b)^6*(b-c)*((b-c)*x₂)^5 by
      unfold tone; ring,hw] at he
    unfold tone at he
    unfold Certificate.repeated
    linear_combination he
  apply (different hr hm hd ha hb hc)
  exact (mul_eq_zero.mp hh).resolve_left (by simp [sub_ne_zero.mpr hab,sub_ne_zero.mpr hac,hx])

omit [IsAlgClosed K] in
theorem no_three (h : Clock 3 4 f S 1) (hf : f.Monic) (hd : f.natDegree = 20)
    (hr : (rad f).natDegree = 8) (he : f = clusters a b c^3 * (X^2-C u))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x₁ ≠ 0) (hy : x₂ ≠ 0) (hs : x₁+x₂+x₃ = 0)
    (ht : a*x₁+b*x₂+c*x₃ = 0)
    (h₁ : Mark J (tone a b c u x₁)) (h₂ : Mark J (tone b a c u x₂))
    (h₃ : Mark J (tone c a b u x₃)) : False := by
  obtain ⟨L,l,hm,hl,hr⟩ := reduce h hf hd hr he
  have hc' : clusters a c b = clusters a b c := by unfold clusters; ring
  have hb' : clusters b c a = clusters a b c := by unfold clusters; ring
  have hw (r s t x : K) : tone r s t u x = tone r t s u x := by unfold tone; ring
  rcases Mark.two h₁ h₂ h₃ with h₄|h₄|h₄
  · exact no_repeat hr hm hl ha hb hc hab hac hx hs ht h₄
  · rw [← hc'] at hr
    exact no_repeat hr hm hl ha hc hb hac hab hx (x₂ := x₃) (x₃ := x₂)
      (by linear_combination hs) (by linear_combination ht) ((hw ..).symm.trans h₄)
  rw [← hb'] at hr
  exact no_repeat hr hm hl hb hc ha hbc hab.symm hy (x₂ := x₃) (x₃ := x₁)
    (by linear_combination hs) (by linear_combination ht) ((hw ..).symm.trans (h₄.trans (hw ..)))

end J2.TripleTwenty
