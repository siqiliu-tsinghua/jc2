module

public import J2.ThreeEightyNine.Quartic.Layout
public import J2.ThreeEightyNine.Quartic.Angles

/-! # Quartic exclusion on the labelled sites -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open ClockReduction Polynomial

variable {ι : Type*}

open scoped Classical

def TwoValues {α : Type*} (t : Finset ι) (g : ι → α) : Prop :=
  ∃ i ∈ t, ∃ j ∈ t, ∀ r ∈ t, g r = g i ∨ g r = g j

theorem TwoValues.change {α β : Type*} {t : Finset ι} {f : ι → α} {g : ι → β}
    (h : TwoValues t f) (he : ∀ i ∈ t, ∀ j ∈ t, f i = f j → g i = g j) : TwoValues t g := by
  obtain ⟨i,hi,j,hj,h⟩ := h
  exact ⟨i,hi,j,hj,fun r hr => (h r hr).imp (he r hr i hi) (he r hr j hj)⟩

theorem TwoValues.polynomial {R : Type*} [CommRing R] {t : Finset ι} {f : ι → R}
    (h : TwoValues t f) : ∃ u v, ∀ i ∈ t, f i ^ 2 = u*f i + v := by
  obtain ⟨i,hi,j,hj,h⟩ := h
  refine ⟨f i+f j,-(f i*f j),fun r hr => ?_⟩
  rcases h r hr with e|e <;> rw [e] <;> ring

noncomputable def tone {R : Type*} [CommRing R] (t : Finset ι) (x : ι → R) (a b : R)
    (i : ι) : R := (x i)^2 * (gap t x i)^3 * (a*x i+b)^13

variable {K : Type*} [Field K] {s t : Finset ι} {o : ι} {w : ι → ℤ}
  {x : ι → K} {a b c : K}

private theorem plane {u v z : K} (he : sites t x = monicFour 1 u v z) {i : ι} (hi : i ∈ t) :
    root u v z (x i) ∧ mark u v (x i) = x i^2*(gap t x i)^3 := by
  have hf := sites_eval x hi
  have hg := sites_derivative x hi
  rw [he] at hf hg
  simp only [monicFour,eval_add,eval_mul,eval_C,eval_X,eval_pow,one_mul,pow_zero,pow_one,mul_one] at hf
  refine ⟨hf,?_⟩
  rw [mark,← hg]
  congr 2
  simp [monicFour]
  ring

theorem Layout.normalized [CharP K 61] (q : Layout s t o w) (hx : Set.InjOn x s)
    (h0 : x o = 0) (h : Signed s x w c (C 1))
    (hn : -(∑ i ∈ t, x i) = 0 ∨ -(∑ i ∈ t, x i) = 1)
    (hab : a ≠ 0 ∨ b ≠ 0) (ht : TwoValues t (tone t x a b)) : False := by
  obtain ⟨u,v,z,he⟩ := expand q.four x
  have hz : z ≠ 0 := by
    have hn : (sites t x).eval 0 ≠ 0 := by
      rw [sites,eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      rw [eval_sub,eval_X,eval_C,sub_ne_zero,← h0]
      exact fun e => q.outside (hx q.light (q.sub hi) e ▸ hi)
    simpa [he,monicFour] using hn
  obtain ⟨G,hg,dg,eq⟩ := q.clock hx h0 h
  rw [he] at eq
  have r := reverse_front hg dg eq
  rcases hn with hn | hn
  · rw [hn] at r
    exact at_infinity r.exceptional hz
  rw [hn] at r he
  obtain ⟨p,l,hl⟩ := ht.polynomial
  refine exclude (t := t.image x) (a := a) (b := b) (u:=p) (v:=l)
    r.normal hz ((Finset.card_image_of_injOn (hx.mono q.sub)).trans q.four) ?_ hab ?_
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (plane he hj).1
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [(plane he hj).2]
    exact hl j hj

theorem tone_scale {y : ι → K} {d k A B : K} (ht : t.card = 4)
    (hs : ∀ i ∈ t, x i = d*y i)
    (he : ∀ i ∈ t, a*x i+b = k*(A*y i+B)) (i : ι) (hi : i ∈ t) :
    tone t x a b i = (d^11*k^13)*tone t y A B i := by
  have hg := gap_affine hi x y 0 d (fun j hj => by rw [zero_add,hs j hj])
  rw [ht] at hg
  rw [tone,tone,he i hi,hg,hs i hi]
  rw [mul_pow k]
  ring

theorem Layout.reduced [CharP K 61] (q : Layout s t o w) (hx : Set.InjOn x s)
    (h0 : x o = 0) (h : Signed s x w c (C 1))
    (hab : a ≠ 0 ∨ b ≠ 0) (ht : TwoValues t (tone t x a b)) : False := by
  by_cases hz : -(∑ i ∈ t, x i) = 0
  · exact q.normalized hx h0 h (.inl hz) hab ht
  let d := (-(∑ i ∈ t, x i))⁻¹
  have hd : d ≠ 0 := inv_ne_zero hz
  let y := fun i => d*x i
  have hy : Set.InjOn y s := fun i hi j hj e => hx hi hj (mul_left_cancel₀ hd e)
  have hg : Signed s y w (d^(s.card-1)*c) (C 1) := by
    intro i hi
    have hu := h i hi
    rw [eval_C,mul_one] at hu
    rw [eval_C,mul_one,gap_affine hi y x 0 d (fun j _ => by simp [y]),← hu]
    ring
  have hs : -(∑ i ∈ t, y i) = 1 := by
    rw [show (∑ i ∈ t, y i) = d*(∑ i ∈ t, x i) from (Finset.mul_sum ..).symm,← mul_neg]
    exact inv_mul_cancel₀ hz
  refine q.normalized (a:=a) (b:=d*b) hy (by simp [y,h0]) hg (.inr hs)
    (hab.imp_right (mul_ne_zero hd)) (ht.change ?_)
  have he := tone_scale (x:=y) (y:=x) (a:=a) (b:=d*b) (A:=a) (B:=b) (d:=d) (k:=d)
    q.four (fun _ _ => rfl) (fun i _ => by dsimp [y]; ring)
  intro i hi j hj e
  rw [he i hi,he j hj,e]

end J2.ThreeEightyNine.Quartic
