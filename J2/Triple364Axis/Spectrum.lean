module

public import J2.Triple364Axis.Separate

/-! # The spectrum of residues in the three triple orbits -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open GD GD.Triples

structure Spectrum (f L : K[X]) (J : K) (w : K → K) : Prop where
  sum : ∑ t ∈ group L 3, w t = 0
  moment : ∑ t ∈ group L 3, t*w t = 0
  mark : ∀ t ∈ group L 3, ∃ z v : K, z^3 = t ∧ w t = z*v ∧ TripleLaw J (amplitude f 3 z) v

omit [CharZero K] in
theorem count (L : K[X]) : (group L 3).card =
    ((Opposite.masses L).map fun i => if i = 3 then 1 else 0).sum := by
  rw [Opposite.masses_sum,Finset.sum_boole,group,Nat.cast_id]

omit [CharZero K] in
theorem mark (he : f = X*clusters a b c^3)
    (hv : ∃ z v : K, z^3 = a ∧ x = z*v ∧ TripleLaw J (amplitude f 3 z) v) :
    Mark J (tone a b c x) := by
  obtain ⟨t,v,rfl,rfl,ht⟩ := hv
  have hs : f = (X-C t)^3*(X*((X^2+C t*X+(C t)^2)*(X^3-C b)*(X^3-C c))^3) := by
    rw [he,clusters,map_pow]
    ring
  have hq : tone (t^3) b c (t*v) = amplitude f 3 t^2*v^5 := by
    rw [amplitude_factor hs]
    simp only [tone,eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X]
    ring
  rw [hq]
  exact ht

variable [IsAlgClosed K]

omit [CharZero K] in
theorem shape (ho : Orbits f L 3 1) (hl : Opposite.masses L = [3,3,3])
    (hm : f.Monic) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hs : group L 3 = {a,b,c}) :
    f = X*clusters a b c^3 := by
  have hf : f = X*expand K 3 L := by rw [ho.split,pow_one]
  have hm' : L.Monic := by
    rw [Monic,hf,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_expand ho.pp] at hm
    exact hm
  have hh (t : K) : L.rootMultiplicity t = 3 ↔ t ∈ [a,b,c] := by
    simp [← mem_group (by decide : 0 < 3),hs]
  obtain ⟨H,hH,he,_⟩ := GD.Triples.split (xs := [a,b,c]) hm'
    (by simp [hab,hac,hbc]) (fun t ht => (hh t).mpr ht) (by
      intro t ht
      by_contra! hn
      have hp := (Opposite.masses_mem L).mpr ⟨t,(root_mem ho.ne).mpr (show
        0 < L.rootMultiplicity t by omega),rfl⟩
      exact ht ((hh t).mp (by simpa [hl] using hp)))
  have hd : L.natDegree = 9 := by rw [← Opposite.masses_total,hl]; rfl
  rw [he,((GD.Triples.monic _).pow 3).natDegree_mul hH,natDegree_pow,GD.Triples.degree] at hd
  simp only [List.length_cons,List.length_nil] at hd
  have ht : H = 1 := by
    have hz : H.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hz,← hz,coeff_natDegree,hH.leadingCoeff,map_one]
  rw [hf,he,ht]
  simp [clusters,core,expand_X,expand_C,mul_assoc]

theorem obstruction (ho : Orbits f L 3 1) (hp : Opposite.masses L = [3,3,3])
    (hm : f.Monic) (hd : f.natDegree = 28) (h : Clock 4 7 f S 1) (hj : J ≠ 0)
    {w : K → K} (hs : Spectrum f L J w) : False := by
  have hv (t : K) (ht : t ∈ group L 3) : w t ≠ 0 := by
    obtain ⟨z,v,hzv,he,hmv⟩ := hs.mark t ht
    rw [he]
    refine mul_ne_zero ?_ (hmv.ne hj)
    intro hz
    apply ho.nz
    apply (rootMultiplicity_pos ho.ne).mp
    rw [← show z^3 = (0:K) by rw [hz]; simp,hzv,(mem_group (by decide)).mp ‹t ∈ group L 3›]
    decide
  have hz (t : K) (ht : t ∈ group L 3) : t ≠ 0 := by
    rintro rfl
    apply ho.nz
    exact (rootMultiplicity_pos ho.ne).mp (by rw [(mem_group (by decide)).mp ht]; decide)
  have h₁ := hs.sum
  have h₂ := hs.moment
  have hc := count L
  rw [hp] at hc
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hc
  have hu := shape ho hp hm hab hac hbc he
  have ha : a ∈ group L 3 := by simp [he]
  have hb : b ∈ group L 3 := by simp [he]
  have hc : c ∈ group L 3 := by simp [he]
  simp [he,hab,hac,hbc] at h₁ h₂
  refine no_three h hm hd (size ho hp) hu (hz _ ha) (hz _ hb) (hz _ hc)
    hab hac hbc (hv _ ha) (hv _ hb) (x₃ := w c) (by linear_combination h₁)
    (by linear_combination h₂) (mark hu (hs.mark _ ha)) (mark ?_ (hs.mark _ hb))
    (mark ?_ (hs.mark _ hc))
  · rw [hu]; unfold clusters; ring
  rw [hu]; unfold clusters; ring

end J2.Triple364Axis
