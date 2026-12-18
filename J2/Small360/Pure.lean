module

public import J2.Small360.Type

/-! # The simple root at the origin forces two simple roots at every parent -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]
variable {U' V' H' : K → Plane K}
namespace Frame
variable (h : Frame P Q R f J D c B a v)
    (s : ∀ z ∈ f.roots.toFinset, ClusterAt P Q D c a v z (U' z) (V' z) (H' z))
include h s

theorem pure : ∀ z ∈ f.roots.toFinset, ∃ t : K,
    (sectionPoly (H' z)).rootMultiplicity t = 3 ∧
    ∀ y : K, y ≠ t → (sectionPoly (H' z)).rootMultiplicity y ≤ 1 := by
  obtain ⟨x,hx⟩ := h.triples s
  obtain ⟨y,_,hy⟩ := h.clocks s
  let r := (1764:K)^5*x^5*y^2
  have hc (z : K) (hz : z ∈ f.roots.toFinset) :
      ∃ t : K, (sectionPoly (H' z)).rootMultiplicity t = 3 ∧
        ((r = 540^5 ∧ ∀ t, (sectionPoly (H' z)).rootMultiplicity t ≠ 2) ∨
        (r = 2500^5 ∧ ∀ t, (sectionPoly (H' z)).rootMultiplicity t ≠ 1)) := by
    obtain ⟨t,ht,hw⟩ := hx z hz
    obtain ⟨S,hs,hL⟩ := hy z hz
    have he : r = (1764*(amplitude (sectionPoly (H' z)) 3 t)^3*S.leadingCoeff^2)^5 := by
      unfold r
      rw [← hw,mul_pow (1764*_) (S.leadingCoeff^2),← pow_mul,mul_comm 2 5,pow_mul,hL,h.scales hz]
      ring
    have g := (s z hz).child h.setup h.data.toFace (h.order hz)
    refine ⟨t,ht,?_⟩
    rcases quartic_type g.monic g.degree g.top ht hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inl ⟨by rw [he,h₁],h₂⟩
    exact .inr ⟨by rw [he,h₁],h₂⟩
  obtain ⟨_,_,h₀⟩ := hc 0 h.zero_mem
  have hr : r = 540^5 :=
    (h₀.resolve_right fun hh => hh.2 0 ((s 0 h.zero_mem).zero rfl)).1
  intro z hz
  obtain ⟨t,ht,hh⟩ := hc z hz
  have ht' := (hh.resolve_right fun hu => by
    have eq := hu.1
    rw [hr] at eq
    norm_num at eq).2
  exact ⟨t,ht,fun _ hn => ((s z hz).child h.setup h.data.toFace (h.order hz)).lower ht ht' hn⟩

end Frame

end J2.Small360
