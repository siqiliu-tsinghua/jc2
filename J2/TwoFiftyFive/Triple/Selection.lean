module

public import J2.TwoFiftyFive.Triple.Shapes
public import J2.TwoFiftyFive.Triple.Reduce
public import J2.TwoFiftyFive.Triple.Compare

/-! # Selecting the residue-field problem with positive total weight -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {ι K F : Type*} [Field K] [Field F] {s t : Finset ι} {m : ι → ℕ}

structure PointSystem (t : Finset ι) (v : ι → F) (m : ι → ℕ) (α β c u : F) : Prop where
  distinct : Set.InjOn v t
  signed : Signed t v (sign m) u (C 1)
  source : u ≠ 0
  powers : Powers t v m α β c

structure Problem (t : Finset ι) (v : ι → F) (m : ι → ℕ) (α β c u : F) : Prop
    extends PointSystem t v m α β c u where
  cases : Cases t m (β = 0)

variable {A : ValuationSubring K} {x : ι → A} {u : A} {a b c : K}
    {z : ResidueField A} [CharP (ResidueField A) 11]

theorem five_bound (h : Distribution s m) (g : Configuration s x (sign m) u 11)
    (p : Powers s (A.subtype ∘ x) m a b c)
    (ht : t = fibre s (red x) z) (hc : t.card = 5) (he : ∑ i ∈ t, m i = 9) :
    num s m 3 ≤ num t m 3 + 1 := by
  have hs : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  by_contra! hn
  have hm := num_sdiff m hs 3
  obtain ⟨i,hi⟩ := Finset.card_pos.mp
    (show 0 < (fibre (s \ t) m 3).card by change 0 < num _ _ _; omega)
  obtain ⟨his,him⟩ := mem_fibre.mp hi
  obtain ⟨hi,hout⟩ := Finset.mem_sdiff.mp his
  have hh : red x i ≠ z := fun e => hout (ht.symm ▸ mem_fibre.mpr ⟨hi,e⟩)
  let r := fibre s (red x) (red x i)
  have hr : r ⊆ s \ t := by
    intro j hj
    obtain ⟨hj,hy⟩ := mem_fibre.mp hj
    exact Finset.mem_sdiff.mpr ⟨hj,fun ht' => hh (hy.symm.trans (mem_fibre.mp (ht ▸ ht')).2)⟩
  have hp : 0 < num r m 3 :=
    Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,him⟩⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨hd,hl,hb⟩ := h.outside_five hs hc he (by omega) hr hp
    (g.dvd (Finset.mem_image_of_mem (red x) hi))
  obtain ⟨y,e,d,_,g₁⟩ := g.resolve (z := red x i) (show 1 < r.card by omega)
  obtain ⟨v,f,l,_,g₂⟩ := g.resolve (z := z) (by rw [← ht,hc]; decide)
  rw [← ht] at g₂
  have h₀ := h.five_bounds hs hc he
  have h₁ := sum_exponent (m := m) (s := r) (fun j hj => h.upper j (Finset.mem_sdiff.mp (hr hj)).1)
  have h₂ := sum_exponent (m := m) (s := t) (fun j hj => h.upper j (hs hj))
  apply p.five_seven (t := r) g₁ g₂ rfl ht hd hc _ _ hl.ge h₀.1
  · unfold size
    omega
  · unfold size
    have := h.bounds.1
    omega

theorem selection (h : Distribution s m) (g : Configuration s x (sign m) u 11)
    (p : Powers s (A.subtype ∘ x) m a b c) (hb : num s m 3 = 3 → b = 0) :
    ∃ (z : ResidueField A) (y : ι → A) (e d α β : A) (w v : ResidueField A),
      let t := fibre s (red x) z
      residue A e = z ∧ Resolved t x y (sign m) u e d ∧
      Problem t (red y) m (residue A α) (residue A β) w v ∧
      (sites (fibre t m 3) y).coeff (num t m 3-1) = 0 ∧
      (α = 1 ∨ β = 1) ∧ ExactPowers s t x y m α β := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨z,hz,ha⟩ := g.positive (by rw [sum_signed,h.count,h.total]; norm_num)
  let t := fibre s (red x) z
  have hs : t ⊆ s := fibre_sub _ _ _
  obtain ⟨hn,hh⟩ := h.shapes hs (by rw [← h.count]; exact g.spread.small z)
    ha (g.dvd hz) (five_bound h g p rfl)
  have ht := g.large (by intro i _; unfold sign; omega) hz
  obtain ⟨y₀,e₀,d,he₀,hd₀⟩ := g.resolve ht
  obtain ⟨e,y,he,hd,hc⟩ := center_resolution hd₀ hn ((num_sub m hs 3).trans h.bounds.1)
  obtain ⟨α,β,w,hp,hl,h₁,hex⟩ := p.reduce hd rfl hn
  obtain ⟨v,hv,hv'⟩ := hd.signed
  refine ⟨z,y,e,d,α,β,w,v,he.trans he₀,hd,⟨⟨hd.distinct,hv',hv,hp⟩,?_⟩,hc,h₁,hex⟩
  unfold Cases at hh ⊢
  exact hh.imp_right (fun h => h.imp_right (fun h => h.imp_right (fun h =>
    h.imp_right (fun h => ⟨hl (hb h.1),h.2⟩))))

end J2.TwoFiftyFive.Triple
