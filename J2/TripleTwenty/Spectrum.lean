module

public import J2.TripleTwenty.Separate
public import J2.Poles.Nodes

/-! # Two or three nonzero orbits cannot support the two vanishing sums -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Polynomial Residue Poles GD GD.Triples

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b c u v z t J l x₁ x₂ x₃ : K} {f L S : K[X]}
open scoped Classical

def pattern (L : K[X]) := Opposite.masses L = [3,3,1,1,1,1] ∨ Opposite.masses L = [3,3,3,1]

structure Spectrum (f L : K[X]) (J : K) (w : K → K) : Prop where
  sum : ∑ t ∈ group L 3, w t = 0
  moment : ∑ t ∈ group L 3, t*w t = 0
  mark : ∀ t ∈ group L 3, ∃ z : K, z^2 = t ∧ TripleLaw J (amplitude f 3 z) (w t)

theorem simple (hp : pattern L) (ha : L.rootMultiplicity a ≠ 3) :
    L.rootMultiplicity a ≤ 1 := by
  by_contra! h
  have hn : L ≠ 0 := by intro he; rw [he,rootMultiplicity_zero] at h; omega
  have hh := (Opposite.masses_mem L).mpr ⟨a,(root_mem hn).mpr (by omega),rfl⟩
  rcases hp with hp|hp <;> simp [hp] at hh <;> omega

theorem count (L : K[X]) : (group L 3).card =
    ((Opposite.masses L).map fun i => if i = 3 then 1 else 0).sum := by
  rw [Opposite.masses_sum,Finset.sum_boole,group,Nat.cast_id]

theorem mark (he : f = clusters a b c^3 * (X^2-C u))
    (hv : ∃ t, t^2 = a ∧ TripleLaw J (amplitude f 3 t) v) : Mark J (tone a b c u v) := by
  obtain ⟨t,rfl,ht⟩ := hv
  have hs : f = (X-C t)^3*(((X+C t)*(X^2-C b)*(X^2-C c))^3*(X^2-C u)) := by
    rw [he,clusters,map_pow]
    ring
  have hq : tone (t^2) b c u v = amplitude f 3 t^2*v^5 := by
    rw [amplitude_factor hs]
    simp only [tone,eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X]
    ring
  rw [hq]
  exact ht

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem shape (ho : Orbits f L 2 0) (hl : Opposite.masses L = [3,3,3,1])
    (hm : f.Monic) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hs : group L 3 = {a,b,c}) :
    ∃ u, f = clusters a b c^3 * (X^2-C u) := by
  have hf : f = expand K 2 L := by rw [ho.split,pow_zero,one_mul]
  have hm' : L.Monic := by rw [Monic,hf,leadingCoeff_expand ho.pp] at hm; exact hm
  have hh (t : K) : L.rootMultiplicity t = 3 ↔ t ∈ [a,b,c] := by
    simp [← mem_group (by decide : 0 < 3),hs]
  obtain ⟨H,hH,he,_⟩ := GD.Triples.split (xs := [a,b,c]) hm'
    (by simp [hab,hac,hbc]) (fun t ht => (hh t).mpr ht)
    (fun t ht => simple (.inr hl) (mt (hh t).mp ht))
  have hd : L.natDegree = 10 := by rw [← Opposite.masses_total,hl]; rfl
  rw [he,((GD.Triples.monic _).pow 3).natDegree_mul hH,natDegree_pow,GD.Triples.degree] at hd
  simp only [List.length_cons,List.length_nil] at hd
  refine ⟨-(H.coeff 0),?_⟩
  have ht := hH.eq_X_add_C (show H.natDegree = 1 by omega)
  rw [hf,he,ht]
  simp [clusters,core,expand_X,expand_C,mul_assoc]

theorem obstruction (ho : Orbits f L 2 0) (hp : pattern L)
    (hm : f.Monic) (hd : f.natDegree = 20) (h : Clock 3 4 f S 1) (hj : J ≠ 0)
    {w : K → K} (hs : Spectrum f L J w) : False := by
  have hv (t : K) (ht : t ∈ group L 3) : w t ≠ 0 := by
    obtain ⟨_,_,ht⟩ := hs.mark t ht
    exact ht.ne hj
  have hz (t : K) (ht : t ∈ group L 3) : t ≠ 0 := by
    rintro rfl
    apply ho.nz
    exact (rootMultiplicity_pos ho.ne).mp (by rw [(mem_group (by decide)).mp ht]; decide)
  have h₁ := hs.sum
  have h₂ := hs.moment
  have hc := count L
  rcases hp with hp|hp
  · rw [hp] at hc
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
    simp [he,hab] at h₁ h₂
    exact mul_ne_zero (sub_ne_zero.mpr hab) (hv a (by simp [he])) (by linear_combination h₂-b*h₁)
  rw [hp] at hc
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hc
  obtain ⟨u,hu⟩ := shape ho hp hm hab hac hbc he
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

end J2.TripleTwenty
