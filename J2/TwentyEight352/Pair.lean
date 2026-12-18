module

public import J2.TwentyEight352.Clock
public import J2.Opposite.Count
public import J2.Poles.Nodes

/-! # The two fifth-power constants cannot give opposite residues -/

@[expose] public section
noncomputable section
namespace J2.TwentyEight352
open Polynomial Residue Poles GD GD.Triples
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b u v z t J l x₁ x₂ : K} {f L S : K[X]}

variable [CharZero K] [IsAlgClosed K]

theorem size (ho : Orbits f L 4 0) (hl : Opposite.masses L = [3,3,1]) :
    (rad f).natDegree = 12 := by
  let φ : ℕ → ℕ := fun n => if 0 < n then 1 else 0
  have hh := ho.sum φ (by decide +kernel)
  rw [ho.order_zero,← Opposite.masses_sum L,hl,Finset.sum_congr rfl (show
      ∀ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z) = 1 from
        fun z hz => ite_eq_left ((root_mem ho.full_ne).mp hz))] at hh
  simpa [rad_degree,φ] using hh

omit [IsAlgClosed K] in
theorem reduce (h : Clock 3 4 f S 1) (hf : f.Monic) (hd : f.natDegree = 28)
    (hr : (rad f).natDegree = 12) (he : f = clusters a b^3 * (X^4-C u)) :
    ∃ L : K[X], ∃ l, L.Monic ∧ L.natDegree = 9 ∧ Relation (clusters a b) (X^4-C u) L l := by
  have mp : ∀ x : K, (X^4-C x).Monic := fun x => monic_X_pow_sub_C _ (by decide)
  have ha := (mp a).mul (mp b)
  have ht : (clusters a b*(X^4-C u)).natDegree = 12 := by
    unfold clusters
    rw [ha.natDegree_mul (mp u),
      (mp a).natDegree_mul (mp b)]
    simp
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  have hr' : clusters a b*(X^4-C u) = rad f := by
    refine eq_of_monic_of_dvd_of_natDegree_le (rad_monic f) (ha.mul (mp u)) (rad_dvd hh.nz ?_)
      (ht.trans hr.symm).le
    intro w hw
    simp only [IsRoot,he,eval_mul,eval_pow,mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at hw ⊢
    exact hw
  rw [← hr'] at hs
  obtain ⟨L,hL⟩ := hs
  have hm := (ha.mul (mp u)).of_mul_monic_left
    (show (clusters a b*(X^4-C u)*L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  rw [hL] at hh
  have hp := (ha.mul (mp u)).natDegree_mul hm
  change (clusters a b*(X^4-C u)*L).natDegree = (clusters a b*(X^4-C u)).natDegree+_ at hp
  have hdeg := hh.degree (by omega) (by omega)
  rw [he] at hh
  exact ⟨_,_,hm,by omega,relation hh⟩

omit [IsAlgClosed K] in
theorem distinguish {A B D : K} (hd : D ≠ 0) (hu : u ≠ 0)
    (hs : A+B = -6*u^2) (hp : A*B = 3*u^4)
    (h₁ : Mark J (D*A^2)) (h₂ : Mark J (-D*B^2)) : False := by
  have he : A^2+B^2 = 30*u^4 := by
    linear_combination (A+B-6*u^2)*hs - 2*hp
  rcases h₁.cases h₂ with hh|hh
  · have hl := mul_ne_zero hd (mul_ne_zero (by norm_num : (30:K) ≠ 0) (pow_ne_zero 4 hu))
    exact hl (by linear_combination -hh - D*he)
  have hl := mul_ne_zero (pow_ne_zero 2 hd)
    (mul_ne_zero (by norm_num : (972:K) ≠ 0) (pow_ne_zero 8 hu))
  exact hl (by linear_combination hh - D^2*(A^2+B^2+30*u^4)*he - 8*D^2*(A*B+3*u^4)*hp)

omit [CharZero K] [IsAlgClosed K] in
theorem mark (he : f = clusters a b^3*(X^4-C u))
    (hv : ∃ z w : K, z^4 = a ∧ v = z^2*w ∧ TripleLaw J (amplitude f 3 z) w) :
    Mark J (4^6*(a-b)^6*v^5*(a*(a-u))^2) := by
  obtain ⟨z,w,rfl,rfl,ht⟩ := hv
  let R : K[X] := X^3+C z*X^2+C (z^2)*X+C (z^3)
  have hf : f = (X-C z)^3*((R*(X^4-C b))^3*(X^4-C u)) := by
    have hx : X^4-C (z^4) = (X-C z)*R := by
      simp only [R,map_pow]
      ring
    rw [he,clusters,hx,mul_assoc (X-C z),mul_pow,mul_assoc]
  have hq : 4^6*(z^4-b)^6*(z^2*w)^5*(z^4*(z^4-u))^2 =
      amplitude f 3 z^2*w^5 := by
    rw [amplitude_factor hf]
    simp only [R,eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X]
    ring
  rw [hq]
  exact ht

end J2.TwentyEight352
