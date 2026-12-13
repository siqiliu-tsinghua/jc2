module

public import J2.Opposite.Slope
public import J2.Transfer.Branch

/-! # A reverse edge tied to the original polynomials -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Opposite
open GD

variable {K : Type*} [Field K] {P Q H : Plane K} {t : ℤ}
  {r s A B p k w : ℕ} {c : K}

def reverseDir (p k : ℕ) := dir p (-(k:ℤ))

theorem col_flip (P : Plane K) : col (flip P) = row P := by
  have he : col.comp (subst (y K) (x K)) = row := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change col (subst _ _ (x K)) = row (x K)
      simp
    · change col (subst _ _ (y K)) = row (y K)
      simp
  exact DFunLike.congr_fun he P

theorem flip_top (ht : Top (mixed p k) P t) :
    Top (reverseDir p k) (flip P) t ∧
    face (reverseDir p k) t (flip P) = flip (face (mixed p k) t P) := by
  have hu : IsWeightedHomogeneous (reverseDir p k) (y K) (mixed p k 0) := by
    rw [mixed_zero]; exact isWeightedHomogeneous_X _ _ _
  have hv : IsWeightedHomogeneous (reverseDir p k) (x K) (mixed p k 1) := by
    rw [mixed_one]; exact isWeightedHomogeneous_X _ _ _
  refine ⟨ht.subst hu hv auto_swap,?_⟩
  rw [flip,ht.bound.face_subst (bound_of_homogeneous hu) (bound_of_homogeneous hv),
    hu.weightedHomogeneousComponent_same,hv.weightedHomogeneousComponent_same]

theorem shift_keller (c : K) : Keller (x K) (y K+C c) :=
  keller_of_jac_one (by simp [jac,x,y])

structure Edge (P Q H : Plane K) (r s A B p k w : ℕ) (c : K) : Prop where
  pp : 0 < p
  slope : p < k
  primitive : p.Coprime k
  lower : p ≤ w
  weight : (w:ℤ) = (p:ℤ)*A-k*B
  homogeneous : IsWeightedHomogeneous (mixed p k) H w
  height : Top (axis 0) H B
  gap : (row H).rootMultiplicity 0 < B
  first : Top (reverseDir p k) (shift c P) (↑(r*w:ℕ))
  second : Top (reverseDir p k) (shift c Q) (↑(s*w:ℕ))
  powers : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
    face (reverseDir p k) (↑(r*w:ℕ)) (shift c P) = C α*(flip H)^r ∧
    face (reverseDir p k) (↑(s*w:ℕ)) (shift c Q) = C β*(flip H)^s

theorem exists_edge [CharZero K] [IsAlgClosed K] (h : Normal P Q r s A B) :
    ∃ (c : K) (H : Plane K) (p k w : ℕ), Edge P Q H r s A B p k w c := by
  obtain ⟨c,p,k,hk,hd,hcop,hr⟩ := start h
  obtain ⟨w,hw,he⟩ := weight hr hk hd
  have hs := slope hr hk hd h.gt hcop
  obtain ⟨H,α,β,_,hh,ht,hx,hα,hβ,hf,hq,hg⟩ := hr.mother hk hd
  have hl := base_gap hr hh ht hx hα hf
  have hp := hr.top
  rw [← he] at hp hq hf hg hh
  rw [← Nat.cast_mul] at hp hf hq hg
  obtain ⟨hp',hf'⟩ := flip_top hp
  obtain ⟨hq',hg'⟩ := flip_top hq
  rw [unflip] at hp' hq' hf' hg'
  rw [hf] at hf'
  rw [hg] at hg'
  refine ⟨c,H,p,k,w,by exact_mod_cast hr.up,hs,hcop,hw,he,hh,hx,hl,hp',hq',
    α,β,hα,hβ,?_,?_⟩
  · rw [hf',flip,map_mul,map_pow,subst_C]
  · rw [hg',flip,map_mul,map_pow,subst_C]

namespace Edge

theorem wp (h : Edge P Q H r s A B p k w c) : 0 < w := h.pp.trans_le h.lower

theorem degree (h : Edge P Q H r s A B p k w c) : (row H).natDegree = B :=
  row_degree h.homogeneous h.height h.pp

theorem ne (h : Edge P Q H r s A B p k w c) : row H ≠ 0 :=
  row_ne_top (by rw [mixed_one]; exact Nat.cast_pos.mpr h.pp) h.homogeneous h.height.nonzero

theorem gaps (h : Edge P Q H r s A B p k w c) : Gaps p (row H) :=
  mixed_gaps h.primitive h.pp (h.pp.trans h.slope) h.homogeneous

theorem clock [CharZero K] (h : Edge P Q H r s A B p k w c)
    (hk : Keller P Q) (hr : 0 < r) :
    ∃ N D, Negative (k-p) w (row H) N D ((p:K)/r) ∧ Character p k N D := by
  have ht : Keller (shift c P) (shift c Q) := (shift_keller c).comp hk
  obtain ⟨N,D,he,hχ⟩ := ht.negative h.first (Nat.cast_pos.mpr (Nat.mul_pos hr h.wp))
    (by rw [reverseDir,dir_zero]; exact Nat.cast_pos.mpr h.pp)
    (by rw [reverseDir,dir_zero,dir_one]; have := h.slope; omega)
  obtain ⟨α,_,_,_,hf,_⟩ := h.powers
  rw [hf,map_mul,col_C,map_pow,col_flip,reverseDir,dir_zero,dir_one,
    show (-((p:ℤ)+ -k)).toNat = k-p by have := h.slope; omega,
    Int.toNat_natCast,Int.cast_natCast] at he
  rw [reverseDir,dir_zero,dir_one,neg_neg] at hχ
  exact ⟨N,D,he.of_power hr h.wp h.ne,hχ⟩

end Edge
end J2.Opposite
