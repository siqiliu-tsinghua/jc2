module

public import J2.GD.OrbitCubic.Symmetric
public import J2.Cover.Representatives

/-! # Passing from twelve simple roots to the three orbit representatives -/

@[expose] public section
noncomputable section
namespace J2.GD.OrbitCubic
open Polynomial Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {f L S : Polynomial K}
    {x y z t c : K} {w : K → K}

omit [IsAlgClosed K] in
theorem unit_order (h : Orbits f L 4 0) (hl : masses L = [1,1,1])
    (hz : z ∈ f.roots.toFinset) : z ≠ 0 ∧ f.rootMultiplicity z = 1 := by
  exact h.common_order (by simp [hl]) hz

/-- Descend the sum and the cubed amplitudes through z ↦ z⁴. -/
theorem descend (h : Orbits f L 4 0)
    (hs : (∑ z ∈ f.roots.toFinset, w z) = 0)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^4 = z^4 → w z = w y)
    (hv : ∀ z ∈ f.roots.toFinset, w z ^ 3 * (eval z (derivative f))^4 = t) :
    ∃ W : K → K, (∑ a ∈ L.roots.toFinset, W a) = 0 ∧
      ∀ a ∈ L.roots.toFinset, W a ^ 3 * (a^3 * (eval a (derivative L))^4) = t/256 := by
  obtain ⟨p,hp,hm,hW⟩ := h.zero_sum hs hc
  refine ⟨fun a => w (p a),hW,?_⟩
  intro a ha
  have he := hv _ (hm a ha)
  rw [h.split,pow_zero,one_mul,derivative_expand,eval_mul,expand_eval,hp,eval_mul,eval_pow,
    eval_X,eval_natCast] at he
  norm_num at he
  rw [← he,← show (p a ^ 4)^3 = a^3 from congrArg (·^3) (hp a)]
  ring

theorem impossible (h : Clock 7 4 f S c) (ho : Orbits f L 4 0)
    (hf : f.Monic) (hl : masses L = [1,1,1]) (ht : t ≠ 0)
    (hs : (∑ z ∈ f.roots.toFinset, w z) = 0)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^4 = z^4 → w z = w y)
    (hv : ∀ z ∈ f.roots.toFinset, w z ^ 3 * (eval z (derivative f))^4 = t) : False := by
  obtain ⟨hm,_,hp⟩ := positions h ho hf hl
  obtain ⟨W,hW,hw⟩ := descend ho hs hc hv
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
  have hh (a : K) (ha : a ∈ L.roots.toFinset) := hw a ha
  have hx := hh x (by simp [he])
  have hy := hh y (by simp [he])
  have hz := hh z (by simp [he])
  simp [hd,derivative_mul] at hx hy hz
  exact no_sum (by simpa only [neg_add_rev] using hp) hxy hxz hyz (div_ne_zero ht (by norm_num))
    hx hy hz hW

end J2.GD.OrbitCubic
