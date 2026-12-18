module

public import J2.Eight351.Reduced
public import J2.Eight351.Compare
public import J2.Eight351.Numerics

/-! # A balanced clock of degree thirty cannot exist -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}
open TripleClock (label)
open TwoFiftyFive.Triple (weightProduct product_map product_outer product_affine)
variable {K : Type*} [Field K] {i : ι}
variable {A : ValuationSubring K} {x y : ι → A} {a d u : A} {z : ResidueField A}

theorem obstruct [CharP (ResidueField A) 19]
    (h : Rows s m) (g : Configuration s x (sign m) u 19)
    (hb : Balanced s (A.subtype ∘ x) m) : False := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨z,hz,hp⟩ := g.positive h.sum
  let t := fibre s (red x) z
  have ht : t ⊆ s := fibre_sub _ _ _
  have ht' : 1 < t.card := g.large h.each.ne hz
  obtain ⟨y,a,d,_,he⟩ := g.resolve ht'
  have hc : num t m 8 = 2 → ∃ r ⊆ s \ t, 0 < num r m 8 ∧ (19 ∣ ∑ i ∈ r, sign m i) ∧
      size t m*(r.card-1) = size r m*(t.card-1) := by
    intro hh
    have h₀ := num_sdiff m ht 8
    rw [hh,h.heavy] at h₀
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num (s \ t) m 8 by omega)
    obtain ⟨hi,hm⟩ := mem_fibre.mp hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    let w := red x i
    let r := fibre s (red x) w
    have hw : w ∈ s.image (red x) := Finset.mem_image_of_mem _ hi
    have hs : r ⊆ s \ t := by
      intro j hj
      obtain ⟨hj,hw'⟩ := mem_fibre.mp hj
      refine Finset.mem_sdiff.mpr ⟨hj,fun h' => hn (mem_fibre.mpr ⟨hi,?_⟩)⟩
      exact hw'.symm.trans (mem_fibre.mp h').2
    obtain ⟨v,b,e,_,he'⟩ := g.resolve (g.large h.each.ne hw)
    have hr : 0 < num r m 8 :=
      Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,hm⟩⟩
    exact ⟨r,hs,hr,g.dvd hw,compare hb he he' rfl rfl (by rw [hh]; decide) hr⟩
  obtain ⟨hh,hs⟩ := h.classify ht (g.dvd hz) hp hc
  obtain ⟨q,hq,hv⟩ := he.signed
  have hn : 0 < num t m 8 := by rw [hh]; decide
  exact reduced (h.each.mono ht) hh hs (by omega) hq he.distinct hv (descend hb he rfl hn)

theorem impossible [CharZero K] {v : ι → K} {c : K}
    (h : Rows s m) (hc : c ≠ 0) (g : Signed s v (sign m) c (C 1))
    (hb : Balanced s v m) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (p := 19) (by decide)
  have hs : s.card = 19+1 := by rw [h.each.count,h.heavy,h.light,h.extra]
  obtain ⟨x,a,d,u,hd,he,hg⟩ := configuration A g hc (by decide) hs h.each.bound
  exact obstruct h hg (hb.affine a d hd he)

end Reduction

end J2.Eight351
