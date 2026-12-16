module

public import J2.FiveSimple.Positions
public import J2.FiveSimple.Trace
public import J2.FiveMixed.Exclude

/-! # Three simple fivefold orbits cannot cancel the central residue -/

@[expose] public section
noncomputable section
namespace J2.FiveSimple
open Polynomial GD Opposite

variable {K : Type*} [Field K] [CharZero K] {f L S T : K[X]} {a b c x y z : K}

open scoped Classical

theorem impossible [IsAlgClosed K] {g : K → K} (h : Clock 14 4 f S 1)
    (ho : Orbits f L 5 1) (hf : f.Monic) (hl : masses L = [1,1,1])
    (hw : FiveMixed.Balance L g) : False := by
  obtain ⟨hm,_,hp⟩ := positions h ho hf hl
  have hW := hw.sum
  have hn : L.roots.toFinset.card = 3 := by
    simpa [masses] using (show (masses L).length = 3 by rw [hl]; rfl)
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hn
  have hd : L = (X-C x)*((X-C y)*(X-C z)) := by
    have hh := (IsAlgClosed.splits L).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count] at hh
    have order (a : K) (ha : a ∈ L.roots.toFinset) : L.roots.count a = 1 := by
      rw [count_roots]
      simpa [hl] using (masses_mem L).mpr ⟨a,ha,rfl⟩
    rw [Finset.prod_congr rfl (show ∀ a ∈ L.roots.toFinset,
      (X-C a)^L.roots.count a = X-C a from fun a ha => by rw [order a ha,pow_one]),
      he,Finset.prod_insert (by simp [hxy,hxz]),Finset.prod_insert (by simp [hyz]),
      Finset.prod_singleton] at hh
    exact hh
  have hp' : L = C 1*X^3+C (-(x+y+z))*X^2+C (x*y+x*z+y*z)*X^1+C (-(x*y*z))*X^0 := by
    rw [hd]
    simp only [map_one,map_neg,map_mul,map_add]
    ring
  rw [hp'] at hp
  simp only [coeff_add,coeff_C_mul_X_pow] at hp
  norm_num at hp
  rw [he,Finset.sum_insert (by simp [hxy,hxz]),Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton,← add_assoc] at hW
  have hh (a : K) (ha : a ∈ L.roots.toFinset) := hw.simple a
    (by simpa [hl] using (masses_mem L).mpr ⟨a,ha,rfl⟩)
  have hx := hh x (by simp [he])
  have hy := hh y (by simp [he])
  have hz := hh z (by simp [he])
  have hc := ho.nz
  simp [hd,derivative_mul] at hx hy hz hc
  refine no_sum (by simpa only [neg_add_rev] using hp :
    Shape (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z))) ?_ hxy hxz hyz hW ?_ ?_ ?_
  · simpa [mul_assoc] using hc
  · convert hx using 1; ring
  · convert hy using 1; ring
  · convert hz using 1; ring

end J2.FiveSimple
