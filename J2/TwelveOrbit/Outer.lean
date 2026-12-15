module

public import J2.TwelveOrbit.Input
public import J2.Poles.Descent
public import J2.Local.Diagonal

/-! # Exterior bounds from a nonzero reversed power residue in the 48/64 column -/

@[expose] public section
noncomputable section
namespace J2.TwelveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

abbrev Full {K : Type*} [Field K] (P Q R : Plane K) (f : K[X]) (J : K) :=
  Data 3 4 8 3 16 5 P Q R f J

omit [CharZero K] [IsAlgClosed K] in
theorem monicQ (h : Full P Q R f J) : MonicY Q 64 :=
  ⟨h.table.second.axis_of_level (by decide),
    Double.monic_slice (m := 16) (n := 4) (γ := 5) h.table.second h.second h.monic h.degree⟩

theorem outer (h : Full P Q R f J) (hz : 0 < f.rootMultiplicity 0)
    (hl : f.rootMultiplicity 0 < 16) :
    Guides Q 32 P 24 24 ∧ OuterOrders Q 64 32 ∧ P ≠ 0 := by
  have hn := pow_ne_zero 4 h.monic.ne_zero
  have ht : Tall Q 32 3 (f^4) := by
    refine ⟨by decide,by decide,layer_border h.second hn _,?_,by rw [natDegree_pow,h.degree]; decide⟩
    apply not_full_of_order hn (z := 0)
    · rw [order_pow h.monic.ne_zero]; omega
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree]; omega
  have hp := pow_ne_zero 3 h.monic.ne_zero
  have he : localJac 32 24 Q P = MvPolynomial.C (-J)*x K^53 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg h.equation
  obtain ⟨hg,hw⟩ := ht.outer (layer_border h.first hp 24) (neg_ne_zero.mpr h.jn)
    (by decide : (↑(53:ℕ):ℤ) = 32+24-3) he
  refine ⟨hg,⟨by decide,?_,?_⟩,fun he => hp (by rw [← h.first,he,map_zero])⟩
  · rw [MvPolynomial.mem_support_iff,← border_coeff,(monicQ h).border_top]; exact one_ne_zero
  intro w A hy hx ha hQ z
  obtain ⟨_,⟨v,hv⟩⟩ := hw hy hx ha hQ z
  apply Int.natCast_dvd_natCast.mp
  exact ⟨11*v-((faceCol w A Q).rootMultiplicity z:ℤ),by linear_combination 11*hv⟩

theorem witness (h : Full P Q R f J) (hz : 0 < f.rootMultiplicity 0)
    (hl : f.rootMultiplicity 0 < 16) (ht : Table Q (P^n) W 64 (48*n) 5)
    (hi : i+32 = 24*n) (he : entry W i (64-1) ≠ 0) : OuterWitness Q 64 32 5 := by
  obtain ⟨T,ht'⟩ := table (n := 48) (monicQ h) (by decide) (γ := 5) (by decide)
    h.table.second h.table.first
  have hj := ht'.source (E' := 288) (F' := 216) h.source.swap (by decide) (by decide) (by decide)
  have hs := hj.power n
  rw [← ht'.invert_power] at hs
  exact (outer h hz hl).2.1.detect (d := 216*n+5-288) (by decide) ht (by decide) hs
    (by decide) he (by omega) (by decide) (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem top (h : Full P Q R f J) (hl : Level (dir 1 1) Q 64) :
    Top (dir 1 1) Q (↑(2*32:ℕ)) ∧ (faceCol (dir 1 1) (↑(2*32:ℕ)) Q).natDegree = 2*32 := by
  have hv : idx 0 64 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff,← border_coeff,(monicQ h).border_top]; exact one_ne_zero
  refine ⟨top_of_mem (by simpa [Level] using hl) hv (by simp [wt_idx]),?_⟩
  simpa using hl.faceCol_degree hv (by decide) (by decide)

/-- A nonzero residue of P^n / Q of the indicated weight restricts the
two components simultaneously, including the double-centre case. -/
theorem rims (h : Full P Q R f J) (hz : 0 < f.rootMultiplicity 0)
    (hu : f.rootMultiplicity 0 < 16) (ht : Table Q (P^n) W 64 (48*n) 5)
    (hi : i+32 = 24*n) (he : entry W i (64-1) ≠ 0) :
    ∃ (U V T : Plane K) (d : K), Full U V T f J ∧ Level (dir 1 1) U 48 ∧
      Level (dir 1 1) V 64 ∧ Rim 24 U d ∧ Rim 32 V d := by
  let A := fun V => ∃ U R W, Full U V R f J ∧ Table V (U^n) W 64 (48*n) 5 ∧ entry W i (64-1) ≠ 0
  have step : ∀ ⦃V l⦄ (b : K), A V → 0 < l → l ≤ 5 → A (subst (x K) (shiftY l b) V) := by
    rintro V l b ⟨U,R,W,g,t,hh⟩ hl hu
    refine ⟨_,_,subst (x K) (shiftY l b) W,g.shear hl hu b,?_,?_⟩
    · simpa only [map_pow] using t.shear hu b
    · rw [Low.shear_entry t.low (by decide)]; exact hh
  obtain ⟨V,⟨U,T,_,g,_,_⟩,hv⟩ := OuterWitness.lower (m := 64) (E := 32)
    (by decide) (by decide) A (by
      rintro _ ⟨_,_,_,h',ht',he'⟩
      exact witness h' hz hu ht' hi he') step
    (show A Q from ⟨P,R,W,h,ht,he⟩) (by decide : 1 ≤ 5) (by decide) h.table.second
  have h₁ (b : K) : Full (tilt b U) (tilt b V) (tilt b T) f J :=
    g.shear (by decide : 0 < 1) (by decide) b
  have hv' (b : K) := hv.tilt (by decide) b
  have h₂ (b : K) := outer (h₁ b) hz hu
  obtain ⟨b,d,hv'',hu''⟩ := two_rims (n := 24) (by decide) (by decide) (top g hv).2
    (Q := U) (fun b => ⟨(top (h₁ b) (hv' b)).1,(h₂ b).2.1.orders,(h₂ b).1,(h₂ b).2.2⟩)
  obtain ⟨t,ht⟩ := top_exists (dir 1 1) (h₂ b).2.2
  have hh := (h₂ b).1 (by decide) (by decide) (top (h₁ b) (hv' b)).1 ht
  rw [dir_zero] at hh
  exact ⟨_,_,_,d,h₁ b,ht.bound.mono (by rw [dir_one]; omega),hv' b,hu'',hv''⟩

end J2.TwelveOrbit
