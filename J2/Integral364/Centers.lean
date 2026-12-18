module

public import J2.Integral364.Clock
public import J2.GD.Triples.Law
public import J2.Opposite.Count
public import J2.Opposite.Masses

/-! # Factoring the two triple orbits and removing the simple factors -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD
open GD.Triples

variable [IsAlgClosed K]

theorem size (ho : Orbits f L 2 1) (hl : Opposite.masses L = [3,3]) :
    (rad f).natDegree = 5 := by
  let φ : ℕ → ℕ := fun n => if 0 < n then 1 else 0
  have hh := ho.sum φ (by decide +kernel)
  rw [ho.order_zero,← Opposite.masses_sum L,hl,Finset.sum_congr rfl (show
      ∀ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z) = 1 from
        fun z hz => ite_eq_left ((root_mem ho.full_ne).mp hz))] at hh
  simpa [rad_degree,φ] using hh

omit [IsAlgClosed K] in
theorem root_clock (h : Clock 11 13 f S 1) (hf : f.Monic) (hd : f.natDegree = 13)
    (hr : (rad f).natDegree = 5) (he : ∀ w, f.IsRoot w → (X*pair a b).IsRoot w) :
    ∃ L : K[X], ∃ l, L.Monic ∧ L.natDegree = 6 ∧
      Clock 11 13 f (X*pair a b*L) l := by
  have mp : ∀ x : K, (X^2-C x).Monic := fun x => monic_X_pow_sub_C _ (by decide)
  have ha : (pair a b).Monic := (mp a).mul (mp b)
  have ht : (X*pair a b).natDegree = 5 := by
    rw [monic_X.natDegree_mul ha,natDegree_X]
    unfold pair
    rw [(mp a).natDegree_mul (mp b)]
    simp
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  have hr' : X*pair a b = rad f := by
    refine eq_of_monic_of_dvd_of_natDegree_le (rad_monic f) (monic_X.mul ha) (rad_dvd hh.nz ?_)
      (ht.trans hr.symm).le
    exact he
  rw [← hr'] at hs
  obtain ⟨L,hL⟩ := hs
  have hm := (monic_X.mul ha).of_mul_monic_left
    (show (X*pair a b*L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  rw [hL] at hh
  have hp := (monic_X.mul ha).natDegree_mul hm
  have hdeg := hh.degree (by omega) (by omega)
  exact ⟨_,_,hm,by omega,hh⟩

omit [CharZero K] in
theorem shape (ho : Orbits f L 2 1) (hl : Opposite.masses L = [3,3])
    (hm : f.Monic) (hab : a ≠ b) (hs : group L 3 = {a,b}) :
    f = X*pair a b^3 := by
  have hf : f = X*expand K 2 L := by rw [ho.split,pow_one]
  have hm' : L.Monic := by
    rw [Monic,hf,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_expand ho.pp] at hm
    exact hm
  have hh (t : K) : L.rootMultiplicity t = 3 ↔ t ∈ [a,b] := by
    simp [← mem_group (by decide : 0 < 3),hs]
  obtain ⟨H,hH,he,_⟩ := GD.Triples.split (xs := [a,b]) hm'
    (by simp [hab]) (fun t ht => (hh t).mpr ht) (by
      intro t ht
      by_contra! hn
      have hp := (Opposite.masses_mem L).mpr ⟨t,(root_mem ho.ne).mpr (show
        0 < L.rootMultiplicity t by omega),rfl⟩
      exact ht ((hh t).mp (by simpa [hl] using hp)))
  have hd : L.natDegree = 6 := by rw [← Opposite.masses_total,hl]; rfl
  rw [he,((GD.Triples.monic _).pow 3).natDegree_mul hH,natDegree_pow,GD.Triples.degree] at hd
  simp only [List.length_cons,List.length_nil] at hd
  have ht : H = 1 := by
    have hz : H.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hz,← hz,coeff_natDegree,hH.leadingCoeff,map_one]
  rw [hf,he,ht]
  simp [pair,core,expand_X,expand_C]

theorem scalar_pair (ho : Orbits f L 2 1) (hl : Opposite.masses L = [3,3])
    (hm : f.Monic) (hd : f.natDegree = 13) (hc : Clock 11 13 f S 1)
    (hf : f = X*pair a b^3) : 338*(a*b)^2-156*(a*b)*(a+b)^2+19*(a+b)^4 = 0 := by
  obtain ⟨T,t,ht,he,hu⟩ := root_clock (a := a) (b := b) hc hm hd (size ho hl) (by
    intro w hw
    rw [hf,IsRoot.def,eval_mul,eval_X,eval_pow] at hw
    rw [IsRoot.def,eval_mul,eval_X]
    rcases mul_eq_zero.mp hw with h|h
    · rw [h,zero_mul]
    rw [eq_zero_of_pow_eq_zero h,mul_zero])
  rw [hf,pair_eq] at hu
  exact quartic hu ht he

end J2.Integral364
