module

public import J2.Seven360.Fourth.Clock.Resolve
public import J2.ClockReduction.Good
public import J2.Seven348.Triple.Mother

/-! # Integrality of the monic clock and its two factors -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


open Good IsLocalRing ClockReduction TwoTwentyEight

variable {A : ValuationSubring K} {M G : K[X]} {c : K}

theorem regular {s : Finset K} {w : K → ℤ}
    (h : Signed s id w c (C 1)) (hc : c ≠ 0)
    (h₀ : (0:K) ∈ s) (h₁ : (1:K) ∈ s) (hs : s.card = 15)
    (hb : ∀ t ⊆ s, (∑ i ∈ t, w i).natAbs < 5189)
    [CharP (ResidueField A) 5189] :
    (∀ z ∈ s, z ∈ A) ∧ ∃ r, Red A c r ∧ r ≠ 0 := by
  let : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩
  obtain ⟨y,a,d,r,_,e,hr,hi,hg⟩ := h.good hc A (by omega) (by omega) hb
  have eq (z) (hz : z ∈ s) : z = d*A.subtype (y z-y 0) := by
    have he := e z hz
    have hf := e _ h₀
    rw [map_sub]
    simp only [id] at he hf
    linear_combination he-hf
  have hn : residue A (y 1-y 0) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun he => one_ne_zero (hi h₁ h₀ he))
  have hd : Red A d (residue A (y 1-y 0))⁻¹ :=
    (Red.one A).solve ⟨_,rfl,rfl⟩ hn ((mul_comm ..).trans (eq 1 h₁).symm) (mul_inv_cancel₀ hn)
  constructor
  · intro z hz
    rw [eq z hz]
    exact A.mul_mem _ _ hd.mem (y z-y 0).property
  have hu : Red A (A.subtype ((w 0:A)*gap s y 0)) r := by
    refine ⟨(w 0:A)*gap s y 0,rfl,?_⟩
    rw [map_mul,map_intCast,gap_map]
    simpa only [eval_C,mul_one,red] using hg 0 h₀
  have hu' := hu.mul (hd.pow (s.card-1))
  rw [map_mul,map_intCast,gap_map,mul_assoc,mul_comm (gap ..),← gap_affine h₀ id
    (A.subtype ∘ y) a d e,h _ h₀,eval_C,mul_one] at hu'
  exact ⟨_,hu',mul_ne_zero hr (pow_ne_zero _ (inv_ne_zero hn))⟩

theorem integral [IsAlgClosed K] [CharZero K]
    (hm : M.Monic) (hg : G.Monic) (dm : M.natDegree = 6) (dg : G.natDegree = 7)
    (hc : c ≠ 0) (he : operator 17 M G = C c)
    (A : ValuationSubring K) [CharP (ResidueField A) 5189] :
    ∃ U V r, RedPoly A M U ∧ RedPoly A G V ∧ Red A c r ∧
      U.natDegree = 6 ∧ V.natDegree = 7 ∧ r ≠ 0 := by
  let f := span K^7*M
  let S := span K*M*G
  have hf : f.Monic := (span_monic.pow _).mul hm
  have hs : S.Monic := (span_monic.mul hm).mul hg
  have hh : J2.Clock 3 4 f S c := by
    refine ⟨by decide,by decide,hf.ne_zero,hc,?_⟩
    unfold f S
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul]
    norm_num [map_ofNat]
    norm_num [operator,map_ofNat] at he
    linear_combination span K^7*M*he
  obtain ⟨h₁,h₂,_,h₃⟩ := clock_roots hh hf hs
  have df : f.natDegree = 20 := by
    unfold f
    rw [natDegree_mul (span_monic.pow _).ne_zero hm.ne_zero,
      natDegree_pow,span_degree,dm]
  have ds : S.natDegree = 15 := by
    unfold S
    rw [natDegree_mul (span_monic.mul hm).ne_zero hg.ne_zero,
      natDegree_mul span_monic.ne_zero hm.ne_zero,span_degree,dm,dg]
  rw [df] at h₂
  rw [ds] at h₁
  obtain ⟨hi,r,hr,hn⟩ := regular (A := A) h₃ hc
    (Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr (by simp [IsRoot,S,span])))
    (Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr (by simp [IsRoot,S,span]))) h₁ (by
      intro b hb
      have ht := Finset.sum_le_sum_of_subset hb (f := fun z => f.rootMultiplicity z)
      have hd := Finset.card_le_card hb
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum]
      omega)
  have hz (z : K) (h : S.IsRoot z) : z ∈ A :=
    hi z (Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr h))
  obtain ⟨U,hU,dU,eU⟩ := Seven348.Triple.lift_roots (A := A) hm
    (fun z h => hz z (by simp [S,IsRoot,h.eq_zero]))
  obtain ⟨V,hV,dV,eV⟩ := Seven348.Triple.lift_roots (A := A) hg
    (fun z h => hz z (by simp [S,IsRoot,h.eq_zero]))
  exact ⟨_,_,_,⟨U,eU,rfl⟩,⟨V,eV,rfl⟩,hr,(hU.natDegree_map _).trans (dU.trans dm),
    (hV.natDegree_map _).trans (dV.trans dg),hn⟩

end Clock

end Fourth

end J2.Seven360
