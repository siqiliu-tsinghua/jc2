module

public import J2.ThreeEightyFour.TwelveResidue
public import J2.ClockReduction.Input
public import J2.ClockReduction.Lagrange
public import J2.ClockReduction.Good

/-! # Good reduction of the eighteen signed sites at 31 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow ClockReduction Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical

variable {s t : Finset K} {O : ValuationSubring K}

def mass (f : K[X]) (z : K) : ℤ := 3*f.rootMultiplicity z-2

omit [CharZero K] [IsAlgClosed K] in
theorem mass_sum (f : K[X]) (s : Finset K) :
    ∑ z ∈ s, mass f z = 3*↑(∑ z ∈ s, f.rootMultiplicity z)-2*↑s.card := by
  simp only [mass,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.cast_sum,mul_comm (↑s.card : ℤ)]

omit [CharZero K] [IsAlgClosed K] in
theorem mass_small (h : Column P Q f J) (hs : s.card = 18)
    (ht : ∑ z ∈ s, f.rootMultiplicity z = 12) (t : Finset K) (hu : t ⊆ s) :
    (∑ z ∈ t, mass f z).natAbs < 31 := by
  have hl (u : Finset K) (he : u ⊆ s) : ∑ z ∈ u, mass f z ≤ 28 := by
    have hb := Finset.sum_le_card_nsmul u (fun z => f.rootMultiplicity z) 3
      (fun z _ => by have := h.orders z; omega)
    have hh := Finset.sum_le_sum_of_subset he (f := fun z => f.rootMultiplicity z)
    rw [smul_eq_mul] at hb
    rw [mass_sum]
    omega
  have ha := hl t hu
  have hb := hl (s \ t) Finset.sdiff_subset
  have hc := Finset.sum_sdiff hu (f := mass f)
  rw [mass_sum f s,ht,hs] at hc
  omega

omit [IsAlgClosed K] in
theorem Column.clock_half (h : Column P Q f J) : ∃ S, Clock 3 2 f S ((1:K)/2) := by
  obtain ⟨S,hS⟩ := h.clock
  refine ⟨S,by decide,by decide,hS.nz,by norm_num,?_⟩
  have he := hS.eqn
  norm_num at he
  have ht : C ((1:K)/2)*2 = 1 := by
    rw [← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_one]
  apply mul_left_cancel₀ (show (2 : K[X]) ≠ 0 by norm_num)
  linear_combination he - f*ht

theorem Column.positions (h : Column P Q f J) (a : Attached P Q)
    (O : ValuationSubring K) [CharP (ResidueField O) 31] :
    ∃ (s : Finset K) (y : K → O) (b d : K) (r : ResidueField O),
      s.card = 18 ∧ f.roots.toFinset ⊆ s ∧ d ≠ 0 ∧
      (∀ i ∈ s, i = b+d*O.subtype (y i)) ∧ r ≠ 0 ∧
      ClockReduction.numerator s (red y) (mass f) = C r := by
  obtain ⟨S,hS⟩ := h.clock_half
  have hsd : 1 < S.natDegree := by
    have he : group f 3 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 3) ((h.three a).ge.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,r,hr,he,hs,ht,_,hv⟩ := clock_input hS h.monic (by rw [h.degree]; decide) hsd
  rw [h.degree] at he ht
  have hl : s.card = 18 := by omega
  have hw : Signed s id (mass f) r (C 1) := by norm_num [mass] at hv ⊢; exact hv
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨y,b,d,k,hd,hy,hk,hi,hh⟩ := hw.good hr O (p := 31) (by omega) (by omega)
    (mass_small h hl ht)
  exact ⟨s,y,b,d,k,hl,hs,hd,hy,hk,hh.numerator_eq hi (by omega)⟩

end J2.ThreeEightyFour.Twelve
