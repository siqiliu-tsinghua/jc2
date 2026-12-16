module

public import J2.TripleDoubles.Clock
public import J2.TripleDoubles.Angle
public import J2.Poles.Factors
public import J2.Path.Witness

/-! # The two orbit contributions cannot cancel -/

@[expose] public section
noncomputable section
namespace J2.TripleDoubles
open Polynomial Residue Poles Cluster MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {f g L : K[X]} {J z a b x y v : K}

omit [IsAlgClosed K] in
theorem incompatible {p q : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (he : (a^2+b^2)^2-5*(a^2+b^2)*(a*b)+13*(a*b)^2 = 0)
    (hp : p^2-3*p+21 = 0) (hq : q^2-3*q+21 = 0)
    (hc : p*a^4+q*b^4 = 0) : False := by
  let u := (a^2+b^2)/(a*b)
  have h : u^2-5*u+13 = 0 := by
    unfold u
    field_simp
    linear_combination he
  rcases eq_or_ne p q with rfl|hn
  · have hp' : p ≠ 0 := by intro he; simp [he] at hp
    have ht := (mul_eq_zero.mp (by rw [mul_add]; exact hc : p*(a^4+b^4) = 0)).resolve_left hp'
    have hu : u^2 = 2 := by
      unfold u
      field_simp
      linear_combination ht
    have hu' : u = 3 := by linear_combination (hu-h)/5
    rw [hu'] at hu
    norm_num at hu
  have hs : p+q = 3 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hp-hq
  have hm : p*q = 21 := by linear_combination p*hs-hp
  have h₁ : p*(a^4-b^4) = -3*b^4 := by linear_combination hc-b^4*hs
  have h₂ : q*(a^4-b^4) = 3*a^4 := by linear_combination a^4*hs-hc
  have h₃ : 7*(a^4-b^4)^2 + 3*a^4*b^4 = 0 := by
    linear_combination (q*(a^4-b^4)*h₁-3*b^4*h₂-(a^4-b^4)^2*hm)/3
  have h₄ : 7*u^4-28*u^2+3 = 0 := by
    unfold u
    field_simp
    linear_combination h₃
  have hu : u = -29/7 := by linear_combination ((7*u^2+35*u+56)*h-h₄)/175
  rw [hu] at h
  norm_num at h

omit [IsAlgClosed K] [CharZero K] in
theorem amplitude_at (hf : f = base a b^2) (hx : x^3 = a) :
    ∃ g, f = (X-C x)^2*g ∧ g.eval x = 9*x^4*(a-b)^2 := by
  refine ⟨((X^2+C x*X+C x^2)*(X^3-C b))^2,?_,?_⟩
  · rw [hf,base,← hx,map_pow]
    ring
  simp only [eval_pow,eval_add,eval_sub,eval_mul,eval_X,eval_C,hx]
  ring

omit [IsAlgClosed K] in
theorem conflict (hj : J ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x^3 ≠ y^3)
    (hc : Clock 4 3 f g 1) (hd : f.natDegree = 12) (hf : f = base (x^3) (y^3)^2)
    (hl : Law J (9*x^4*(x^3-y^3)^2) v)
    (hr : Law J (9*y^4*(y^3-x^3)^2) (-v)) : False := by
  obtain ⟨p,hp,h₁⟩ := hl
  obtain ⟨q,hq,h₂⟩ := hr
  have ha := pow_ne_zero 3 hx
  have hb := pow_ne_zero 3 hy
  obtain ⟨T,hT,ht⟩ := divide hc hd hf ha hb hne
  have hv : v ≠ 0 := by intro h; simp [h,hj] at h₁
  apply incompatible ha hb (position hT ht) hp hq
  apply mul_left_cancel₀ (show 5*(9:K)^3*(x^3-y^3)^6*v^5 ≠ 0 by simp [sub_ne_zero.mpr hne,hv])
  linear_combination h₂-h₁

theorem Pair.exclude (h : Pair P Q f L J) : False := by
  classical
  have hm : ∀ i ∈ Opposite.masses L, i = 2 := by simp [h.orders]
  have ho := h.orbits
  obtain ⟨w,hs,hw⟩ := AtIndex.root_sum (r := 9) (m := 12) h.zero
    (c := 1) (by rw [map_pow,h.first,← pow_mul,map_one,one_mul])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hv (t : K) (ht : t ∈ f.roots.toFinset) :
      Value (center t (P^3)) (center t (Q^2)) 18 100 4 (w t) := by
    have ht' := hw t ((mem_roots ho.full_ne).mp (Multiset.mem_toFinset.mp ht))
    rwa [(ho.common_order hm ht).2] at ht'
  obtain ⟨r,hr,hr',he⟩ := ho.zero_sum hs (fun x hx y hy hxy =>
    Cover.agree (h.small.pow 3) (h.large.pow 2) (by decide) (a := 1) (by decide)
      (by decide) (by decide) (by decide) (ho.common_order hm hx).1 hxy (hv x hx) (hv y hy))
  have hc : L.roots.toFinset.card = 2 := by
    have hu := congrArg List.length h.orders
    rwa [Opposite.masses,List.length_insertionSort,List.length_map,Finset.length_toList] at hu
  obtain ⟨a,b,hn,ht⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ L.roots.toFinset := by rw [ht]; simp
  have hb : b ∈ L.roots.toFinset := by rw [ht]; simp
  rw [ht,Finset.sum_pair hn] at he
  have hL : L.Monic := by
    have h' := h.monic.leadingCoeff
    rwa [ho.split,pow_zero,one_mul,leadingCoeff_expand ho.pp] at h'
  have hdeg : L.natDegree = 2+2 := by have := h.degree; have := ho.total; omega
  have hf : f = base ((r a)^3) ((r b)^3)^2 := by
    have hh := pair_roots hL hdeg (hm _ ((Opposite.masses_mem L).mpr ⟨a,ha,rfl⟩))
      (hm _ ((Opposite.masses_mem L).mpr ⟨b,hb,rfl⟩)) hn
    rw [base,hr,hr,ho.split,pow_zero,one_mul,hh,map_mul,map_pow,map_pow,
      map_sub,map_sub,expand_X,expand_C,expand_C,mul_pow]
  obtain ⟨hx,hx'⟩ := ho.common_order hm (hr' a ha)
  obtain ⟨hy,hy'⟩ := ho.common_order hm (hr' b hb)
  obtain ⟨A,hA,hA'⟩ := amplitude_at hf rfl
  have hf' : f = base ((r b)^3) ((r a)^3)^2 := by rw [hf,base,base,mul_comm]
  obtain ⟨B,hB,hB'⟩ := amplitude_at hf' rfl
  have hl := local_law h hx' hA (hv _ (hr' a ha))
  have hu := local_law h hy' hB (hv _ (hr' b hb))
  rw [hA'] at hl
  rw [hB',eq_neg_of_add_eq_zero_right he] at hu
  obtain ⟨_,hh⟩ := h.clock
  exact conflict h.jn hx hy (by rwa [hr,hr]) hh h.degree hf hl hu

theorem sixteenth (g : Routed P Q H z 3 5 45 18 45 18 3 1 9 2 12 ⟨45,9,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 4)
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,_,hh⟩ := child h
  exact hh.exclude

end J2.TripleDoubles
