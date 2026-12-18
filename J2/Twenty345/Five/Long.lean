module

public import J2.Twenty345.Five.Short
public import J2.Twenty345.Affine

/-! # The long case with six to eight complementary sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

structure Long (G : Polynomial F) (j : ℕ) (z w : F) : Prop where
  monic : G.Monic
  degree : G.natDegree = 6+j
  ne : z ≠ w
  bound : j ≤ 2
  left : G.eval z ≠ 0
  right : G.eval w ≠ 0
  low : ∃ E, E.natDegree ≤ 1 ∧ (X-C z)^5 ∣ G - E*(X-C w)^j
  clock : ∃ U V : Polynomial F, ∃ r : F, r ≠ 0 ∧ U.natDegree ≤ 4 ∧ V.natDegree < 5-j ∧
    U.coeff 4 = 7 ∧ derivative G*((X-C z)^5*(X-C w)^(5-j)) -
      (U*(X-C w)^(5-j)+V*(X-C z)^5)*G = C r

section
variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {a₀ : ResidueField A} {i : ι}
variable {a₁ : ResidueField A} {B : Polynomial A}
variable [CharP (ResidueField A) 5]

theorem Centers.long (p : Centers s x m a₀ a₁ j) (h : Patch s x m u)
    (l : Law s x m B) (hb : B.natDegree ≤ 1) (hu : u ∣ 5) (hc : s.card = 16) :
    Long (part s (red x) m 0) j a₀ a₁ := by
  have hg : num s m 0 = 6+j := by have := p.size;omega
  have hd : (part s (red x) m 0).natDegree = 6+j := by rw [part_degree,hg]
  obtain ⟨E,he,hf⟩ := p.square h l hb hu
  have h₀ := part_nonzero p.left.extra
  have h₁ := part_nonzero p.right.extra
  refine ⟨part_monic ..,hd,p.ne,p.bound,h₀,h₁,⟨E,he.trans hb,hf⟩,?_⟩
  obtain ⟨r,q⟩ := h.reduce hu (by omega)
  have ht : (fibre s (red x) a₀).card = 5 := shape_card p.left
  have hk := p.small_size
  have hj := p.bound
  obtain ⟨U,hU,ha,hU'⟩ := q.pole a₀ (image_of_card (by omega)) 7
    (by rw [shape_sum p.left];decide)
  obtain ⟨V,hV,_,hV'⟩ := q.pole a₁ (image_of_card (by omega)) ((j:ℤ)-1)
    (by rw [shape_sum p.right];omega)
  rw [sites_fibre,ht,p.outside.1] at hU'
  rw [sites_fibre,hk,p.outside.2] at hV'
  rw [ht] at hU ha
  rw [hk] at hV
  refine ⟨U,V,-r,neg_ne_zero.mpr q.nonzero,by omega,hV,by simpa using ha,?_⟩
  rw [map_neg]
  exact pair_clock p.ne h₀ h₁ hU hV (by omega) hU' hV' (h.extra_dvd hu q p.separate)

end

end J2.Twenty345.Five
