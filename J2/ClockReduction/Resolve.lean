module

public import J2.ClockReduction.Contract
public import J2.ClockReduction.Scale

/-! # The reduction and the single blow-up of each nontrivial residue class -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {K ι : Type*} [Field K] {s t : Finset ι} {w : ι → ℤ} {p : ℕ}
    {A : ValuationSubring K} {x y : ι → A} {c a d : A} {z : ResidueField A}

structure Configuration (s : Finset ι) (x : ι → A) (w : ι → ℤ) (c : A) (p : ℕ) : Prop where
  count : s.card = p+1
  bound : ∀ i ∈ s, (w i).natAbs < p
  distinct : Set.InjOn x s
  spread : Spread s (red x)
  ne : c ≠ 0
  signed : Signed s x w c (C 1)

structure Resolved (t : Finset ι) (x y : ι → A) (w : ι → ℤ) (c a d : A) : Prop where
  scale : ∀ i ∈ t, x i = a+d*y i
  ne : d ≠ 0
  small : residue A d = 0
  size : ∃ r : A, IsUnit r ∧ c = d^(t.card-1)*r
  distinct : Set.InjOn (red y) t
  signed : ∃ u, u ≠ 0 ∧ Signed t (red y) w u (C 1)

variable [CharP (ResidueField A) p] [Fact p.Prime]

theorem Configuration.dvd (h : Configuration s x w c p) (hz : z ∈ s.image (red x)) :
    (p:ℤ) ∣ ∑ i ∈ fibre s (red x) z, w i :=
  h.signed.weight_dvd h.distinct h.count hz

theorem Configuration.resolve (h : Configuration s x w c p)
    (ht : 1 < (fibre s (red x) z).card) :
    ∃ (y : ι → A) (a d : A), residue A a = z ∧ Resolved (fibre s (red x) z) x y w c a d := by
  let t := fibre s (red x) z
  have hs : t ⊆ s := fibre_sub _ _ _
  have hi := h.distinct.mono hs
  have hz : z ∈ s.image (red x) := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one ht)
    exact Finset.mem_image.mpr ⟨i,mem_fibre.mp hi⟩
  obtain ⟨U,_,hu,_,_,he⟩ := h.signed.restrict h.distinct
    (by rw [Polynomial.map_C,map_one]) one_ne_zero hz
  obtain ⟨y,a,d,ha,hd,hd',hy,hx⟩ := shrink ht hi (b := z) (fun i hi => (mem_fibre.mp hi).2)
  have hp := h.signed.scale_prime h.distinct h.spread h.count h.bound h.ne
  obtain ⟨h₀,h₁,h₂⟩ := hu.resolved hi (fun i hi => h.bound i (hs hi))
    ((Finset.card_le_card hs).trans h.count.le) h.ne hp hx hd hd' (by rw [ha]; exact he) hy
  exact ⟨y,a,d,ha,hx,hd,hd',h₀,h₁,h₂⟩

omit [CharP (ResidueField A) p] [Fact p.Prime] in
theorem configuration {v : ι → K} {u : K} (A : ValuationSubring K)
    (h : Signed s v w u (C 1)) (hu : u ≠ 0) (hp : 0 < p)
    (hs : s.card = p+1) (hw : ∀ i ∈ s, (w i).natAbs < p) :
    ∃ (x : ι → A) (a d : K) (r : A), d ≠ 0 ∧ (∀ i ∈ s, v i = a+d*A.subtype (x i)) ∧
      Configuration s x w r p := by
  obtain ⟨x,a,d,r,hd,he,hr,hi,hx,h₀⟩ := h.normalize hu A (by omega) (h.injective hu one_ne_zero)
  exact ⟨x,a,d,r,hd,he,hs,hw,hi,hx,hr,h₀⟩

end J2.ClockReduction
