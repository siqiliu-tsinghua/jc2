module

public import J2.Twelve.Symmetric
public import J2.Cover.Representatives

/-! # Sum the double-root amplitudes on the quadratic cover -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial GD Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {f L S : K[X]}
    {t c : K} {w : K → K}

theorem no_cancellation (h : Clock 5 4 f S c) (ho : Orbits f L 2 0)
    (hf : f.Monic) (hl : masses L = [2,2,2]) (ht : t ≠ 0)
    (hs : (∑ z ∈ f.roots.toFinset, w z) = 0)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^2 = z^2 → w z = w y)
    (hv : ∀ B : K[X], f = B^2 → ∀ z ∈ f.roots.toFinset,
      w z ^ 3 * (eval z (derivative B))^4 = t) : False := by
  obtain ⟨hL,hn,hp⟩ := positions h ho hf hl
  specialize hv (expand K 2 (rad L)) (by rw [ho.split,pow_zero,one_mul]; conv_lhs => rw [hL,map_pow])
  obtain ⟨g,hg,hm,hs'⟩ := ho.zero_sum hs hc
  have hw (a : K) (ha : a ∈ L.roots.toFinset) :
      w (g a)^3*(a^2*(eval a (derivative (rad L)))^4) = t/16 := by
    have he := hv _ (hm a ha)
    rw [derivative_expand,eval_mul,expand_eval,hg,eval_mul,eval_pow,eval_X,eval_natCast] at he
    norm_num at he
    rw [← he,← show (g a ^ 2)^2 = a^2 from congrArg (·^2) (hg a)]
    ring
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hn
  have hd : rad L = (X-C x)*((X-C y)*(X-C z)) := by
    rw [rad,he,Finset.prod_insert (by simp [hxy,hxz]),Finset.prod_insert (by simp [hyz]),
      Finset.prod_singleton]
  have hp' : rad L = C 1*X^3+C (-(x+y+z))*X^2+C (x*y+x*z+y*z)*X^1+C (-(x*y*z))*X^0 := by
    rw [hd]
    simp only [map_one,map_neg,map_mul,map_add]
    ring
  rw [hp'] at hp
  simp only [coeff_add,coeff_C_mul_X_pow] at hp
  norm_num at hp
  rw [he,Finset.sum_insert (by simp [hxy,hxz]),Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton,← add_assoc] at hs'
  have hx := hw x (by simp [he])
  have hy := hw y (by simp [he])
  have hz := hw z (by simp [he])
  simp [hd,derivative_mul] at hx hy hz
  exact no_sum (by simpa only [neg_add_rev] using hp) hxy hxz hyz (div_ne_zero ht (by norm_num))
    hx hy hz hs'

end J2.Twelve
