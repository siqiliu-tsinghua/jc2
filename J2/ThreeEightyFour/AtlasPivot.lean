module

public import J2.ThreeEightyFour.AtlasLarge

/-! # One linear quotient and the degree of its remainder -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ}

theorem step_division (hu : U.natDegree = n) (hv : V.natDegree = n+1) (hn : 0 < n) :
    ∃ e Z, e.natDegree = 1 ∧ Z.natDegree < n ∧ V = e*U+Z := by
  let e := V/U
  let Z := V%U
  have hz : Z.natDegree < n := by
    rw [← hu]
    exact natDegree_mod_lt _ (by omega)
  have he : V = e*U+Z := by rw [mul_comm,add_comm];exact (EuclideanDomain.mod_add_div _ _).symm
  have ht : (e*U).natDegree = n+1 := by
    rw [eq_sub_iff_add_eq.mpr he.symm,natDegree_sub_eq_left_of_natDegree_lt (by omega),hv]
  have hh := ne_zero_of_natDegree_gt (show 0 < (e*U).natDegree by omega)
  rw [natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at ht
  exact ⟨_,_,by omega,hz,he⟩

/-- The first quotient and the reduced square relation. The quotient c
is polynomial even when U and V share a factor. -/
structure Pivot (q : ℕ) (U V H e Z w c : K[X]) : Prop where
  range : q = 6 ∨ q = 7
  du : U.natDegree = q-3
  dv : V.natDegree = q-2
  dh : H.natDegree ≤ q-5
  highest : q = 7 → (27*U^3-32*H*V^2).natDegree ≤ 11
  de : e.natDegree = 1
  dz : Z.natDegree ≤ q-4
  first : V = e*U+Z
  second : w*U = 8*Z^2+H
  third : c*V = w^2+8*w*e*Z-8*e^2*H+27*U

variable [CharP K p]

theorem Blocks.pivot [IsAlgClosed K] (h : Blocks q A D L f U V H) (hp : 40 < p) :
    ∃ e Z w c, Pivot q U V H e Z w c ∧ -9*f = w+8*e*V+8*e*Z ∧
      c = 108*L+144*e*f+64*e^2*V-8*e*w := by
  have df := h.large hp
  have hq := h.range
  obtain ⟨_,dv,_,du⟩ := h.sizes hp
  have dh := h.ceiling hp
  obtain ⟨e,Z,de,dz,he⟩ := step_division (n := q-3) (U := U) (V := V)
    (by omega) (by omega) (by omega)
  let s := -9*f
  let w := s-8*e*V-8*e*Z
  let c := 108*L-16*e*s+64*e^2*V-8*e*w
  have hw : w*U = 8*Z^2+H := by
    dsimp only [w,s]
    linear_combination -h.next + 8*(V+Z)*he
  have hc : c*V = w^2+8*w*e*Z-8*e^2*H+27*U := by
    have h₁ : (w+8*e*Z)^2+27*U = (c+8*e*w)*V := by
      dsimp only [w,s,c]
      linear_combination 27*h.square
    linear_combination -h₁ - 8*e*w*he - 8*e^2*hw
  refine ⟨e,Z,w,c,⟨hq,by omega,by omega,by omega,?_,de,by omega,he,hw,hc⟩,?_,?_⟩
  · rintro rfl
    exact h.highest hp (by omega)
  · dsimp only [w,s]; ring
  dsimp only [c,s]
  ring

namespace Pivot

theorem short (h : Pivot q U V H e Z w c) (hp : 40 < p) (hz : Z.natDegree < q-4) :
    False := by
  have du := h.du
  have dv := h.dv
  have dh := h.dh
  have de := h.de
  have hq := h.range
  have n8 : (8:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Blocks.scalar (K := K) (n := 8) (by decide) (by omega : 8 < p))
  have n27 : (27:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Blocks.scalar (K := K) (n := 27) (by decide) (by omega : 27 < p))
  have nu := ne_zero_of_natDegree_gt (show 0 < U.natDegree by omega)
  have nv := ne_zero_of_natDegree_gt (show 0 < V.natDegree by omega)
  have dw : w = 0 ∨ w.natDegree+U.natDegree ≤ 2*(q-5) := by
    by_cases hw : w = 0
    · exact .inl hw
    right
    rw [← natDegree_mul hw nu,h.second]
    compute_degree; omega
  have dw' : w.natDegree = 0 := by
    rcases dw with rfl|dw
    · simp
    omega
  have hc : c = 0 := by
    by_contra h₁
    have h₂ : (c*V).natDegree ≤ q-3 := by rw [h.third];compute_degree; omega
    rw [natDegree_mul h₁ nv] at h₂
    omega
  have ht := h.third
  rw [hc,zero_mul] at ht
  rcases hq with rfl|rfl
  · have hw := dw.resolve_right (by omega)
    rw [hw] at ht
    have hh : H = -8*Z^2 := by
      have hh := h.second
      rw [hw,zero_mul] at hh
      linear_combination -hh
    have dz : Z.natDegree = 0 := by
      by_cases h₁ : Z = 0
      · simp [h₁]
      rw [hh,natDegree_mul (neg_ne_zero.mpr n8) (pow_ne_zero 2 h₁),natDegree_neg,
        natDegree_ofNat,natDegree_pow] at dh
      omega
    have hh' : (27*U).natDegree ≤ 2 := by
      rw [show 27*U = 8*e^2*H by linear_combination -ht,hh]
      compute_degree; omega
    rw [natDegree_mul n27 nu,natDegree_ofNat] at hh'
    omega
  have hl : (81*U^3).natDegree ≤ 11 := by
    rw [show 81*U^3 = -(27*U^3-32*H*V^2) - 4*U^2*(w^2+8*w*e*Z) -
        32*H*Z*(V+e*U) by
      linear_combination -4*U^2*ht - 32*H*(V+e*U)*h.first]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · apply (natDegree_sub_le ..).trans
      exact max_le (by rw [natDegree_neg]; exact h.highest rfl) (by compute_degree; omega)
    compute_degree; omega
  have n3 : (3:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Blocks.scalar (K := K) (n := 3) (by decide) (by omega : 3 < p))
  have n81 := mul_ne_zero n3 n27
  rw [show (3:K[X])*27 = 81 by norm_num] at n81
  rw [natDegree_mul n81 (pow_ne_zero 3 nu),natDegree_ofNat,natDegree_pow] at hl
  omega

end Pivot

end J2.ThreeEightyFour.Atlas
