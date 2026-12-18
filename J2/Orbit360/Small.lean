module

public import J2.Orbit360.Trace
public import J2.ClockReduction.Input
public import J2.ClockReduction.Lagrange
public import J2.ClockReduction.Positive
public import J2.Good.Blowup

/-! # Reduction of the octic clock at nineteen -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


theorem sum_red {g : ι → ResidueField O} (hr : ∀ i ∈ S, Red O (h i) (g i)) :
    Red O (∑ i ∈ S, h i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Red.zero O
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hr _ (Finset.mem_insert_self ..)).add (ih fun j hj => hr _ (Finset.mem_insert_of_mem hj))

theorem prod_red {g : ι → ResidueField O} (hr : ∀ i ∈ S, Red O (h i) (g i)) :
    Red O (∏ i ∈ S, h i) (∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Red.one O
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hr _ (Finset.mem_insert_self ..)).mul (ih fun j hj => hr _ (Finset.mem_insert_of_mem hj))

theorem gap_ne (hi : i ∈ S) (hx : Set.InjOn h S) : gap S h i ≠ 0 := by
  rw [gap,Finset.prod_ne_zero_iff]
  intro j hj
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  exact sub_ne_zero.mpr fun he => hn (hx hj hi he.symm)

theorem gap_insert (h : ι → K) (hj : j ∉ S) (hi : i ∈ S) :
    gap (insert j S) h i = gap S h i * (h i-h j) := by
  have ht := gap_subset h (Finset.subset_insert j S) hi
  rw [Finset.insert_sdiff_of_notMem _ hj,Finset.sdiff_self] at ht
  simpa [sites] using ht

theorem near_gap (hy : Set.InjOn (red y) T) (hi : i ∈ T) :
    residue O (gap T y i) ≠ 0 := by
  rw [gap_map]
  exact gap_ne hi hy

theorem numerator_const (h : ι → K) (hw : ∀ i ∈ S, (w i : K) = (n : K)) :
    numerator S h w = C (n : K)*derivative (sites S h) := by
  unfold numerator sites
  rw [derivative_prod_finset,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hw i hi,derivative_X_sub_C,mul_one]

variable {P Q : Plane K} {f : K[X]} {J γ δ : K}

def weight (f : K[X]) (z : K) : ℤ := 5*f.rootMultiplicity z-2

theorem weight_sum (f : K[X]) (S : Finset K) :
    (∑ z ∈ S, weight f z) = 5*↑(∑ z ∈ S, f.rootMultiplicity z)-2*↑S.card := by
  simp only [weight,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_sum,mul_comm (↑S.card : ℤ)]

theorem Octic.setup [CharZero K] [IsAlgClosed K] (h : Octic P Q f J γ δ)
    (hl : ∀ z, f.rootMultiplicity z ≤ 4) (O : ValuationSubring K) :
    ∃ (S : Finset K) (x : K → O) (r t : K) (c : O),
      f.roots.toFinset ⊆ S ∧ t ≠ 0 ∧
      (∀ i ∈ S, i = r+t*O.subtype (x i)) ∧ Configuration S x (weight f) c 19 ∧
      (∑ i ∈ S, weight f i) = 0 := by
  obtain ⟨A,hA⟩ := h.clock
  have hd : 1 < A.natDegree := by
    have hu := (Finset.card_le_card hA.support).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
    have ht := Finset.sum_le_card_nsmul f.roots.toFinset (fun z => f.rootMultiplicity z) 4
      (fun z _ => hl z)
    rw [GD.degree_sum,h.degree,smul_eq_mul] at ht
    omega
  obtain ⟨S,c,hc,he,hs,ht,_,hv⟩ := clock_input hA h.monic (by rw [h.degree]; decide) hd
  rw [h.degree] at he ht
  have h₀ : S.card = 19+1 := by omega
  have hw : ∀ i ∈ S, (weight f i).natAbs < 19 := by
    intro i _
    have := hl i
    unfold weight
    omega
  have hv' : Signed S id (weight f) c (C 1) := by norm_num [weight] at hv ⊢; exact hv
  obtain ⟨x,r,t,b,hn,hx,hg⟩ := configuration O hv' hc (by decide) h₀ hw
  exact ⟨S,x,r,t,b,hs,hn,hx,hg,by rw [weight_sum,ht,h₀]; decide⟩

end J2.Orbit360
