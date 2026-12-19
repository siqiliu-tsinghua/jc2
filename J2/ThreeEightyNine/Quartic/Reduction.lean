module

public import J2.ThreeEightyNine.Quartic.Sites
public import J2.ClockReduction.Good

/-! # Reducing the four heavy sites and their two possible values at 61 -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open ClockReduction Polynomial IsLocalRing

variable {K ι : Type*} [Field K]

open scoped Classical

variable {s t : Finset ι} {o : ι} {w : ι → ℤ}

theorem Layout.bound (q : Layout s t o w) (u : Finset ι) (hu : u ⊆ s) :
    (∑ i ∈ u, w i).natAbs < 61 := by
  let v := u ∩ t
  have hv : v ⊆ u := Finset.inter_subset_left
  have hc : v.card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans q.four.le
  have hj : (u \ v) ⊆ s \ t := by
    intro i hi
    obtain ⟨h,hv⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hu h,fun hi => hv (Finset.mem_inter.mpr ⟨h,hi⟩)⟩
  have hk := Finset.card_le_card hj
  rw [Finset.card_sdiff_of_subset q.sub,q.count,q.four] at hk
  have hp : (∑ i ∈ v, w i) = (v.card:ℤ)*13 := by
    rw [Finset.sum_congr (g:=fun _ => (13:ℤ)) rfl
      (fun i h => q.heavy i (Finset.mem_inter.mp h).2),Finset.sum_const,nsmul_eq_mul]
  have hb : ∀ i ∈ u \ v, -3 ≤ w i ∧ w i ≤ 0 := by
    intro i hi
    by_cases he : i = o
    · rw [he,q.single]; decide
    obtain ⟨h,hv⟩ := Finset.mem_sdiff.mp (hj hi)
    rw [q.other _ h he hv]; decide
  have hl := Finset.sum_le_sum (s:=u \ v) (f:=fun _ => (-3:ℤ)) (g:=w) (fun i h => (hb i h).1)
  have hr := Finset.sum_nonpos (s:=u \ v) (f:=w) (fun i h => (hb i h).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  rw [← Finset.sum_sdiff hv,hp]
  omega

private theorem primitive (O : ValuationSubring K) {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (A B : O) (k : K), k ≠ 0 ∧ a = k * O.subtype A ∧ b = k * O.subtype B ∧
      (residue O A ≠ 0 ∨ residue O B ≠ 0) := by
  by_cases ha : a = 0
  · refine ⟨0,1,b,h.resolve_left (not_not.mpr ha),by simp [ha],by simp,Or.inr (by simp)⟩
  by_cases hb : b = 0
  · exact ⟨1,0,a,ha,by simp,by simp [hb],Or.inl (by simp)⟩
  rcases O.mem_or_inv_mem (a/b) with he|he
  · refine ⟨⟨a/b,he⟩,1,b,hb,?_,by simp,Or.inr (by simp)⟩
    exact (mul_div_cancel₀ a hb).symm
  rw [inv_div] at he
  refine ⟨1,⟨b/a,he⟩,a,ha,by simp,?_,Or.inl (by simp)⟩
  exact (mul_div_cancel₀ b ha).symm

theorem tone_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : ι → R) (a b : R) (i : ι) :
    φ (tone t x a b i) = tone t (φ ∘ x) (φ a) (φ b) i := by
  simp only [tone,map_mul,map_pow,map_add,gap_map,Function.comp_apply]

theorem Layout.impossible [CharZero K] (q : Layout s t o w)
    {x : ι → K} {a b c : K} (h0 : x o = 0) (hc : c ≠ 0) (h : Signed s x w c (C 1))
    (hab : a ≠ 0 ∨ b ≠ 0) (ht : TwoValues t (tone t x a b)) : False := by
  have : Fact (Nat.Prime 61) := ⟨by decide⟩
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 61)
  obtain ⟨y,u,d,r,hd,hy,_,hi,hs⟩ := h.good hc O (p:=61) (by rw [q.count]; decide)
    (by rw [q.count]; decide) q.bound
  let z := fun i => y i - y o
  have hz (i : ι) : red z i = red y i - red y o := map_sub (residue O) _ _
  have hf : Set.InjOn (red z) s := by
    intro i hi' j hj' e
    rw [hz,hz] at e
    exact hi hi' hj' (sub_left_inj.mp e)
  have ht' : Signed s (red z) w r (C 1) := by
    intro i h'
    rw [gap_affine h' (red z) (red y) (-(red y o)) 1
      (fun j _ => by rw [hz,one_mul]; ring),one_pow,one_mul,eval_C]
    simpa only [eval_C] using hs i h'
  obtain ⟨A,B,k,hk,ha,hb,hm⟩ := primitive O
    (show a*d ≠ 0 ∨ b ≠ 0 from hab.imp_left (fun h => mul_ne_zero h hd))
  have he : ∀ i ∈ t, x i = d*(O.subtype ∘ z) i := by
    intro i h'
    dsimp only [Function.comp_apply,z]
    rw [map_sub,hy i (q.sub h')]
    linear_combination (hy o q.light).symm + h0
  have hl : ∀ i ∈ t, a*x i+b = k*(O.subtype A*(O.subtype ∘ z) i + O.subtype B) := by
    intro i h'
    rw [he i h',← mul_assoc,ha,hb,mul_add,mul_assoc]
  have hh := tone_scale q.four he hl
  refine q.reduced hf (by rw [hz,sub_self]) ht' hm (ht.change ?_)
  intro i hi' j hj' hij
  rw [hh i hi',hh j hj'] at hij
  have hv := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 11 hd) (pow_ne_zero 13 hk)) hij
  rw [← tone_map,← tone_map] at hv
  rw [red,← tone_map,← tone_map]
  exact congrArg (residue O) (Subtype.ext hv)

end J2.ThreeEightyNine.Quartic
