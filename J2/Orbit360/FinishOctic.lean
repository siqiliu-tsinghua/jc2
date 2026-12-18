module

public import J2.Orbit360.ReadThree
public import J2.Orbit360.Pure

/-! # The degree-eight branch in the 3 to 4 family -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open ClockReduction IsLocalRing Opposite
open scoped Classical
variable [CharZero K] [IsAlgClosed K] {γ δ : K} {s : Finset K}

theorem Octic.mixed (h : Octic P Q f J γ δ) (hf : Mixed f) (hs : Satellites f s)
    (hd : x K^4 ∣ Q^3-P^4) : False := by
  obtain ⟨O,hO⟩ := Good.over_prime K (p := 19) (by decide)
  obtain ⟨S,T,a,y,t,b,d,c,g⟩ := h.nest hf hs O
  rcases g.shape with ⟨_,hv⟩ | ⟨ht,hv⟩
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hv
    obtain ⟨hu,ht⟩ := Finset.mem_inter.mp (show i ∈ s ∩ T by rw [hi]; simp)
    have hq : red y i-red y 0 ≠ 0 := by
      have hh := g.gap hu ht
      rw [map_sub] at hh
      exact hh
    obtain ⟨_,_,he⟩ := h.specialize hd g hq
    rw [hi] at he
    exact he.single (div_self hq)
  obtain ⟨q,hq,hy⟩ := g.triple ht hv
  obtain ⟨_,_,he⟩ := h.specialize hd g hq
  exact he.triple hy hv

theorem track82 (g : Routed P Q H z 3 4 72 18 72 18 9 2 18 7 8 ⟨72,18,[]⟩) : False := by
  obtain ⟨U,V,J,t,h,hp,hq⟩ := input g (by decide)
  obtain ⟨R,G,f,J,γ,δ,h,hf|hf⟩ := h.octic hp hq
  · exact (h 0).pure hf
  obtain ⟨s,hs⟩ := hf.sites (h 0).monic (h 0).degree
  have hn : Octic R G f J γ δ := by simpa [fixQ] using h 0
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.count]; decide)
  obtain ⟨c,hc⟩ := normal hn.toFace (hs.order i hi)
  exact (h c).mixed hf hs hc

end J2.Orbit360
