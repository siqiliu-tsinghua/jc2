module

public import J2.GD.Positive.Character
public import J2.Univariate.Orbits

/-! # The polynomial part on the space of orbit representatives -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2
open GD

variable {K : Type*} [Field K] {f L S g κ : Polynomial K} {m n p e k : ℕ} {c : K}

theorem Orbits.supported (h : Orbits f L p e) : GD.Supported p f.natDegree f := by
  intro i hi
  rw [h.split,coeff_X_pow_mul'] at hi
  split_ifs at hi with hle
  · rw [coeff_expand h.pp] at hi
    split_ifs at hi with hd
    · rw [h.total]
      refine ((Nat.modEq_iff_dvd' hle).mpr hd).symm.trans ?_
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
    exact (hi rfl).elim
  exact (hi rfl).elim

theorem Orbits.nontrivial (h : Orbits f L p e) (hl : 0 < L.natDegree) :
    ∃ i < f.natDegree, f.coeff i ≠ 0 := by
  refine ⟨e,by rw [h.total]; exact Nat.lt_add_of_pos_right (Nat.mul_pos h.pp hl),?_⟩
  rw [h.split,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    expand_eval,zero_pow h.pp.ne']
  exact h.nz

theorem Orbits.centered (h : Orbits f L p e) (hp : 1 < p) (hl : 0 < L.natDegree) :
    GD.Centered f := by
  obtain ⟨_,hi,_⟩ := h.nontrivial hl
  exact h.supported.centered hp (by omega)

theorem Orbits.order_zero (h : Orbits f L p e) : f.rootMultiplicity 0 = e := by
  have hn := h.full_ne
  rw [h.split] at hn ⊢
  rw [rootMultiplicity_mul hn,order_pow X_ne_zero,rootMultiplicity_eq_zero
    (show ¬(expand K p L).IsRoot 0 from by rw [IsRoot,expand_eval,zero_pow h.pp.ne']; exact h.nz),
    rootMultiplicity_eq_natTrailingDegree]
  simp

namespace GD

/-- The positive part is X times a polynomial in X^p. -/
def OrbitPart (m n p k : ℕ) (f κ : Polynomial K) : Prop :=
  Part m n (1+p*k) f (X*expand K p κ)

theorem OrbitPart.data (h : OrbitPart m n p k f κ) (hp : 0 < p) :
    κ.Monic ∧ κ.natDegree = k := by
  have hm := Part.monic h
  rw [Monic,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_expand hp] at hm
  have hn := Monic.ne_zero (show κ.Monic from hm)
  have hd := Part.degree h
  rw [natDegree_X_mul ((expand_ne_zero hp).mpr hn),natDegree_expand,
    Nat.mul_comm κ.natDegree,Nat.add_comm] at hd
  exact ⟨hm,Nat.mul_left_cancel hp (Nat.add_left_cancel hd)⟩

variable [CharZero K]

theorem orbit_part_exists (ho : Orbits f L p e) (hp : 1 < p) (hl : 0 < L.natDegree)
    (hn : 0 < n) (hr : m*f.natDegree = n*(1+p*k)) :
    ∃ κ : Polynomial K, OrbitPart m n p k f κ := by
  obtain ⟨_,hi,_⟩ := ho.nontrivial hl
  obtain ⟨g,hg⟩ := part_exists hn hr (by omega)
  have hs : Supported p 1 g := fun i hi => (hg.character ho.supported i hi).trans
    ((Nat.modEq_iff_dvd' (Nat.le_add_right 1 (p*k))).mpr (by simp)).symm
  obtain ⟨κ,rfl⟩ := hs.factor ho.pp hp
  exact ⟨κ,hg⟩

variable [IsAlgClosed K]

theorem orbit_ratio (ho : Orbits f L p e) (hp : 1 < p) (hl : 0 < L.natDegree)
    (he : Clock m n f S c) :
    ∃ k : ℕ, 0 < k ∧ m*f.natDegree = n*(1+p*k) := by
  have hn := ho.nontrivial hl
  obtain ⟨_,hi,_⟩ := hn
  have hd : 0 < f.natDegree := by omega
  have hs : 1 < S.natDegree := by
    by_contra! hs
    obtain ⟨a,ha⟩ := he.linear_root hd hs
    rw [ho.total] at ha
    by_cases hz : a = 0
    · rw [hz,ho.order_zero] at ha
      have := Nat.mul_pos ho.pp hl
      omega
    rw [ho.order hz] at ha
    have ht := order_le_degree L (a^p)
    have hh := Nat.mul_lt_mul_of_pos_right hp hl
    rw [one_mul] at hh
    omega
  have hq := he.degree hd hs
  obtain ⟨g,hg⟩ := part_exists he.den hq hd
  obtain ⟨k,hk,hk'⟩ := hg.rotation he hp ho.supported (ho.nontrivial hl) hs
  exact ⟨k,hk,by rwa [hk'] at hq⟩

end GD
end J2
