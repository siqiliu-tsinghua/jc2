module

public import J2.FourHundred.FifteenTwoAmplitudes
import J2.Residue.ReadZoom

/-! # Reading the second and seventh rows of the normalized ratio -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

variable [CharZero K]

theorem Data.degree (h : Data P Q J) : (border (P^2)).natDegree = 12 := by
  obtain ⟨b,_,_,hp,_⟩ := h.initial
  rw [map_pow,hp,natDegree_pow,(sm_lead b).1]

theorem second (h : Data P Q J) (hv : AtIndex (P^2) Q 12 n 2 v) (hn : 2 < n) : v = 0 := by
  obtain ⟨b,hb,_,hp,hq⟩ := h.initial
  obtain ⟨h₁,_,h₂,g₂⟩ := flat h hb hp hq
  have he := hv.amplitude hn (by decide) h.degree (.inr rfl)
    (fun _ => by rw [pow_two,first_product,h₁]; ring)
  rw [show coeffX (P^2) 2 = 0 by
    rw [pow_two,next_product (.inr rfl) (fun _ => .inl h₁),h₂];ring,
    g₂,mul_zero,zero_mul,sub_zero] at he
  exact he.unique (Amplitude.small (by rw [natDegree_zero,natDegree_pow,h.degree];decide))

theorem first (h : Data P Q J) (hp : border P = sm b) (hq : border Q = lg b)
    (hv : AtIndex (P^2) (y K*Q) 12 n 0 v) (hn : 0 < n) : v = b/2 := by
  obtain ⟨R,hd,he,hu⟩ := hv.read_zero hn (by decide) h.degree
  have ht : Amplitude (border (P^2)) (border (y K*Q)) v := by
    refine ⟨R,?_,?_,hu⟩
    · rw [h.degree]
      by_cases hr : R = 0
      · rw [hr,natDegree_zero];decide
      exact (natDegree_lt_iff_degree_lt hr).mpr hd
    · rw [← coeff_natDegree,h.degree]
      exact he
  rw [map_pow,hp,map_mul,border_y,hq] at ht
  exact ht.unique (primary b)

theorem seventh (h : Data P Q J) (hb : b ≠ 0) (hp : border P = sm b) (hq : border Q = lg b)
    (hk : entry P 7 7 = k) (hv : AtIndex (P^2) Q 12 n 7 v) (hn : 7 < n) :
    v = -5*b*k/22 := by
  obtain ⟨e,t⟩ := normalize h hb hp hq hk
  have hu (j : ℕ) (hj : j < 7) (hg : gap j) : coeffX (P^2) j = 0 := by
    have hh := gap_lower j hj hg
    have hl : ∀ i < j, gap i → coeffX P i = 0 :=
      fun i hi hg => (t.vanish i (hi.trans hj) hg).1
    rw [pow_two,hh.product hl hl,(t.vanish j hj hg).1]
    ring
  have he := (cut_index hv e).sparse_variation hn (by decide) h.degree gap_top gap_lower hu
    (fun j hj a => (t.vanish j hj a).2)
  have hs : ∀ j < 7, gap j → coeffX P j = 0 := fun j hj a => (t.vanish j hj a).1
  obtain ⟨c,d,hr⟩ := t.right
  rw [map_pow,show coeffX (P^2) 7 = _ by rw [pow_two,gap_top.product hs hs],
    hp,t.large,t.left,hr] at he
  exact he.unique (secondary b k c d)

end J2.FourHundred.FifteenTwo.Jet
