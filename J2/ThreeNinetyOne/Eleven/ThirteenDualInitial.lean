module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualRay

/-! # The shape of the scaled root perturbation at the joint scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

local notation "L" => Good.linear
variable {δ : K}

theorem First.precision (sc : First O ξ d S T A B Q) (hs : ξ.Small O)
    (h₇ : Red O (d*7) 0) (h₆ : Red O (d*h.coeff 6^7) 0) : Precision O h ξ d := by
  refine ⟨⟨hs,h₇,?_⟩,h₆⟩
  intro m hm hd
  exact sc.higher hs (by unfold allowed at hm; unfold useMon level at hd; unfold front; omega)
    (by unfold useMon at hd; omega)

variable (fr : Fold.Frame O f h r δ D F H)
include fr

theorem variation (hi : i < 49) :
    Red O (δ^2*(h.coeff i-(L 1^40).coeff i)) (H.coeff i) := by
  have ht := fr.diff.coeff i
  rw [coeff_C_mul,coeff_sub,← fr.agree.coeff hi] at ht
  exact ht

theorem centered (hi : i < 49) :
    Red O (δ^2*(h.coeff i-entry i)) (H.coeff i) := by
  have ht := root_slot (Fold.lower fr.nz fr.small fr.seven (by decide : 2 < 14)) hi
  convert (variation fr hi).add ht using 1 <;> ring

theorem sixth :
    Red O (δ^2*h.coeff 6) (H.coeff 6) := by
  have ht := centered fr (by decide : 6 < 49)
  rwa [show entry 6 = 0 from rfl,Int.cast_zero,sub_zero] at ht

theorem lower_sixth (hi : i < 14) :
    Red O (δ^i*h.coeff 6^7) 0 := by
  have ht := (sixth fr).pow 7
  rw [mul_pow,← pow_mul] at ht
  exact Fold.lower fr.nz fr.small ht hi

variable [CharP (ResidueField O) 7]

theorem first (hp : ξ = params h p q) : ∃ S T A B Q, First O ξ (δ^2) S T A B Q := by
  subst ξ
  have h₂ := centered fr (by decide : 2 < 49)
  have h₃ := centered fr (by decide : 3 < 49)
  have h₄ := centered fr (by decide : 4 < 49)
  have h₅ := centered fr (by decide : 5 < 49)
  have h₇ := centered fr (by decide : 7 < 49)
  rw [show entry 2 = 3 from rfl,Int.cast_ofNat] at h₂
  rw [show entry 3 = 3 from rfl,Int.cast_ofNat] at h₃
  rw [show entry 4 = 5 from rfl,Int.cast_ofNat] at h₄
  rw [show entry 5 = 1 from rfl,Int.cast_one] at h₅
  rw [show entry 7 = 5 from rfl,Int.cast_ofNat] at h₇
  have h4 := (Red.ofNat O 4).inv (char_ne 4 (by decide))
  have hs : ∃ S, Red O (δ^2*(Jet.point h).s) S := by
    have h' := (((((Red.ofNat O 4).neg.mul h₂).add ((Red.ofNat O 2).mul h₃)).add
      ((Red.ofNat O 2).mul h₄)).sub ((Red.ofNat O 4).mul h₅)).mul h4
    exact ⟨_,by convert h' using 1; simp only [Jet.point,Jet.coords]; ring⟩
  have ht : ∃ T, Red O (δ^2*(Jet.point h).t) T := by
    have h' := (((((Red.ofNat O 16).mul h₂).sub ((Red.ofNat O 5).mul h₃)).sub
      ((Red.ofNat O 2).mul h₄)).add ((Red.ofNat O 5).mul h₅)).mul h4
    exact ⟨_,by convert h' using 1; simp only [Jet.point,Jet.coords]; ring⟩
  have ha : ∃ A, Red O (δ^2*(Jet.point h).a) A := by
    have h' := ((((Red.ofNat O 8).neg.mul h₂).add ((Red.ofNat O 3).mul h₃)).sub h₅).mul h4
    exact ⟨_,by convert h' using 1; simp only [Jet.point,Jet.coords]; ring⟩
  have hb : ∃ B, Red O (δ^2*(Jet.point h).b) B := by
    have h' := (((((Red.ofNat O 12).neg.mul h₂).add ((Red.ofNat O 3).mul h₃)).add
      ((Red.ofNat O 2).mul h₄)).sub ((Red.ofNat O 3).mul h₅)).mul h4
    exact ⟨_,by convert h' using 1; simp only [Jet.point,Jet.coords]; ring⟩
  obtain ⟨S,hs⟩ := hs
  obtain ⟨T,ht⟩ := ht
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  have h₀ := Fold.lower fr.nz fr.small hs (by decide : 0 < 2)
  rw [pow_zero,one_mul] at h₀
  have hs₂ := hs.mul h₀
  have hst := ht.mul h₀
  refine ⟨S,T,A,B,H.coeff 7-A-4*B,hs,ht,ha,?_,?_⟩
  · convert (hb.sub ((Red.ofNat O 5).mul hst)).sub ((Red.ofNat O 5).mul hs₂) using 1
    · simp only [params]
      ring
    ring
  convert ((((h₇.sub ha).sub ((Red.ofNat O 4).mul hb)).sub ((Red.ofNat O 2).mul hst)).sub
    ((Red.ofNat O 3).mul hs₂)) using 1
  · simp only [params]
    ring
  ring

variable [CharZero K] [IsAlgClosed K]

theorem start (y : Source O h v z ξ) : ∃ S T A B, First O ξ (δ^2) S T A B 0 ∧
    H = Fold.ray S T A B (0-B) := by
  obtain ⟨S,T,A,B,Q,sc⟩ := first fr y.coors
  have pr := sc.precision y.small (Fold.lower fr.nz fr.small fr.seven (by decide : 2 < 14))
    (lower_sixth fr (by decide))
  have he := sc.q_zero y pr
  subst Q
  refine ⟨S,T,A,B,sc,?_⟩
  have hh : H.natDegree ≤ 48 := by
    apply fr.diff.degree
    have hl : (L (1:K)).natDegree ≤ 1 := by simpa using lin_degree (1:K) 1
    have hr := fr.degree
    compute_degree!
    omega
  have hr : (Fold.ray S T A B (0-B)).natDegree ≤ 48 := by
    have hl : (L (1:ResidueField O)).natDegree ≤ 1 := by simpa using lin_degree (1:ResidueField O) 1
    unfold Fold.ray
    compute_degree!
    omega
  ext i
  by_cases hi : i < 49
  · exact (variation fr hi).unique (sc.ray y pr hi)
  rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by omega))]

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
