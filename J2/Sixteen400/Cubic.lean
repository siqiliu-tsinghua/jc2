module

public import J2.FiveRows.Place
public import J2.Good.Horner
public import J2.FiveSimple.Positions

/-! # Lifting the three distinct positions over 199 -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial GD Opposite Good IsLocalRing
open scoped Classical

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable {x e t r : K} {O : ValuationSubring K}

private theorem factor (h : Red O (u*v) 0) : Red O u 0 ∨ Red O v 0 := by
  by_cases hu : u ∈ O
  · obtain ⟨s,hs⟩ := Red.exists_of_mem hu
    by_cases hz : s = 0
    · exact .inl (hz ▸ hs)
    exact .inr (h.solve hs hz rfl (mul_zero _))
  have hn : u ≠ 0 := fun h => hu (by rw [h]; exact zero_mem _)
  exact .inr (by simpa [inv_mul_cancel_left₀ hn] using (Red.reciprocal hu).mul h)

theorem monic_form (hm : l.Monic) (hd : l.natDegree = 3)
    (ha : l.coeff 2 = e*x) (hb : l.coeff 1 = e^2*b) (hc : l.coeff 0 = e^3*c) :
    l = X^3+C (e*x)*X^2+C (e^2*b)*X+C (e^3*c) := by
  have ht : l.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  calc
    l = _ := l.as_sum_range_C_mul_X_pow
    _ = _ := by
      rw [hd]
      norm_num [Finset.sum_range_succ,ha,hb,hc,ht]
      ring

variable [CharP (ResidueField O) 199]

theorem locate [IsAlgClosed K] (hm : L.Monic) (hl : masses L = [1,1,1]) (he₀ : e ≠ 0)
    (hc : L = X^3+C (e*x)*X^2+C (e^2*b)*X+C (e^3*c))
    (hx : Red O x 40) (hb : Red O b 13) (hc' : Red O c 115) {n : ℕ}
    (hr : (n : ZMod 199)^3+40*n^2+13*n+115 = 0) :
    ∃ a ∈ L.roots.toFinset, Red O (a/e) n := by
  have hn : L.roots.toFinset.card = 3 := by
    simpa [masses] using (show (masses L).length = 3 by rw [hl]; rfl)
  obtain ⟨u,v,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hn
  have hd : L = (X-C u)*((X-C v)*(X-C z)) := by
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
  have hp : Red O ((n:K)^3+x*n^2+b*n+c) 0 := by
    let φ := ZMod.castHom (dvd_refl 199) (ResidueField O)
    have hr' : (n : ResidueField O)^3+40*n^2+13*n+115 = 0 := by
      simpa only [map_add,map_mul,map_pow,map_natCast,map_ofNat,map_zero] using congrArg φ hr
    rw [← hr']
    exact ((((Red.nat O n).pow 3).add (hx.mul ((Red.nat O n).pow 2))).add
      (hb.mul (Red.nat O n))).add hc'
  have hh : ((n:K)-u/e)*(((n:K)-v/e)*((n:K)-z/e)) = (n:K)^3+x*n^2+b*n+c := by
    have hg := congrArg (eval (n*e)) (hd.symm.trans hc)
    simp only [eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow] at hg
    field_simp
    linear_combination hg
  rw [← hh] at hp
  have step (a : K) (ha : Red O ((n:K)-a/e) 0) : Red O (a/e) n := by
    simpa using (Red.nat O n).sub ha
  rw [he]
  rcases factor hp with hu | hs
  · exact ⟨u,by simp,step u hu⟩
  rcases factor hs with hv | hz
  · exact ⟨v,by simp,step v hv⟩
  exact ⟨z,by simp,step z hz⟩

end J2.Sixteen400
