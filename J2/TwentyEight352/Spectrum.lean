module

public import J2.TwentyEight352.Pair

/-! # A nonzero quadratic moment on either fourfold diagram -/

@[expose] public section
noncomputable section
namespace J2.TwentyEight352
open Polynomial Residue Poles GD GD.Triples
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b u v z t J l x₁ x₂ : K} {f L S : K[X]}

def pattern (L : K[X]) := Opposite.masses L = [3,1,1,1,1] ∨ Opposite.masses L = [3,3,1]

structure Spectrum (f L : K[X]) (J : K) (w : K → K) : Prop where
  sum : ∑ t ∈ group L 3, w t = 0
  mark : ∀ t ∈ group L 3, ∃ z v : K, z^4 = t ∧ w t = z^2*v ∧ TripleLaw J (amplitude f 3 z) v

theorem simple (hp : pattern L) (ha : L.rootMultiplicity a ≠ 3) :
    L.rootMultiplicity a ≤ 1 := by
  by_contra! h
  have hn : L ≠ 0 := by intro he; rw [he,rootMultiplicity_zero] at h; omega
  have hh := (Opposite.masses_mem L).mpr ⟨a,(root_mem hn).mpr (by omega),rfl⟩
  rcases hp with hp|hp <;> simp [hp] at hh <;> omega

theorem count (L : K[X]) : (group L 3).card =
    ((Opposite.masses L).map fun i => if i = 3 then 1 else 0).sum := by
  rw [Opposite.masses_sum,Finset.sum_boole,group,Nat.cast_id]

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem shape (ho : Orbits f L 4 0) (hl : Opposite.masses L = [3,3,1])
    (hm : f.Monic) (hab : a ≠ b) (hs : group L 3 = {a,b}) :
    ∃ u, f = clusters a b^3 * (X^4-C u) := by
  have hf : f = expand K 4 L := by rw [ho.split,pow_zero,one_mul]
  have hm' : L.Monic := by rw [Monic,hf,leadingCoeff_expand ho.pp] at hm; exact hm
  have hh (t : K) : L.rootMultiplicity t = 3 ↔ t ∈ [a,b] := by
    simp [← mem_group (by decide : 0 < 3),hs]
  obtain ⟨H,hH,he,_⟩ := GD.Triples.split (xs := [a,b]) hm'
    (by simp [hab]) (fun t ht => (hh t).mpr ht)
    (fun t ht => simple (.inr hl) (mt (hh t).mp ht))
  have hd : L.natDegree = 7 := by rw [← Opposite.masses_total,hl]; rfl
  rw [he,((GD.Triples.monic _).pow 3).natDegree_mul hH,natDegree_pow,GD.Triples.degree] at hd
  simp only [List.length_cons,List.length_nil] at hd
  refine ⟨-(H.coeff 0),?_⟩
  have ht := hH.eq_X_add_C (show H.natDegree = 1 by omega)
  rw [hf,he,ht]
  simp [clusters,core,expand_X,expand_C]

theorem obstruction (ho : Orbits f L 4 0) (hp : pattern L)
    (hm : f.Monic) (hd : f.natDegree = 28) (h : Clock 3 4 f S 1) (hj : J ≠ 0)
    {w : K → K} (hs : Spectrum f L J w) : False := by
  have hz (t : K) (ht : t ∈ group L 3) : t ≠ 0 := by
    rintro rfl
    apply ho.nz
    exact (rootMultiplicity_pos ho.ne).mp (by rw [(mem_group (by decide)).mp ht]; decide)
  have hv (t : K) (ht : t ∈ group L 3) : w t ≠ 0 := by
    obtain ⟨z,v,he,hw,hl⟩ := hs.mark t ht
    have hn : z ≠ 0 := by rintro rfl; exact hz t ht (by simp [← he])
    rw [hw]
    exact mul_ne_zero (pow_ne_zero _ hn) (hl.ne hj)
  have ht := hs.sum
  have hc := count L
  rcases hp with hp|hp
  · rw [hp] at hc
    obtain ⟨a,he⟩ := Finset.card_eq_one.mp hc
    exact hv a (by simp [he]) (by simpa [he] using ht)
  rw [hp] at hc
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ group L 3 := by simp [he]
  have hb : b ∈ group L 3 := by simp [he]
  obtain ⟨u,hu⟩ := shape ho hp hm hab he
  have hn : u ≠ 0 := by
    rintro rfl
    have hz := (rootMultiplicity_pos hm.ne_zero).mpr
      (show f.IsRoot 0 by simp [hu,IsRoot])
    rw [ho.order_zero] at hz
    contradiction
  obtain ⟨R,l,hr,h₉,hr'⟩ := reduce h hm hd (size ho hp) hu
  rw [pair_eq] at hr'
  obtain ⟨hs₁,hs₂⟩ := (read_clock hr' hr h₉).values (hz _ ha) (hz _ hb)
  have he' : f = clusters b a^3*(X^4-C u) := by rw [hu,clusters,clusters,mul_comm (X^4-C a)]
  have hw : w b = -w a := by
    simp [he,hab] at ht
    linear_combination ht
  have hm' := mark he' (hs.mark b hb)
  rw [hw] at hm'
  apply distinguish (D := 4^6*(a-b)^6*w a^5) (by simp [sub_ne_zero.mpr hab,hv _ ha])
    hn hs₁ hs₂ (mark hu (hs.mark a ha))
  rwa [show -(4^6*(a-b)^6*w a^5)*(b*(b-u))^2 = 4^6*(b-a)^6*(-w a)^5*(b*(b-u))^2 by ring]

end J2.TwentyEight352
