module

public import J2.LogBlock.Zoom
public import J2.Univariate.Clock

/-! # The exact scale when the two multiplicities admit no proper moving block -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

/-- A possible nonzero residue class must exhaust the moving block. -/
def Rigid (e p q : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ p → j ≤ q → 0 < i+j → (5*i)%25 = (4*j)%25 →
    e = 0 ∧ i = p ∧ j = q

def Centered (e : ℕ) (P : O[X]) :=
  e = 0 → (P.natDegree:E) ≠ 0 ∧ P.coeff (P.natDegree-1) = 0

theorem nonzero_root [IsAlgClosed K] {f : K[X]} (hf : f.Monic) (hn : f ≠ X^f.natDegree) :
    ∃ z : K, z ≠ 0 ∧ 0 < f.rootMultiplicity z := by
  obtain ⟨A,ha,he,hu⟩ := isolate hf 0
  rw [map_zero,sub_zero] at he
  have hd : A.natDegree ≠ 0 := by
    intro hz
    rw [eq_one_of_monic_natDegree_zero ha hz,one_mul] at he
    exact hn (by rw [he,natDegree_X_pow])
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root A (by
    rw [degree_eq_natDegree ha.ne_zero];exact_mod_cast hd)
  refine ⟨z,fun h => hu (by subst z; exact hz),(rootMultiplicity_pos hf.ne_zero).mpr ?_⟩
  rw [IsRoot.def,he,eval_mul,hz.eq_zero,zero_mul]

theorem centered_bound {f : K[X]} (hf : f.Monic) (hd : (f.natDegree:K) ≠ 0)
    (he : f.coeff (f.natDegree-1) = 0) {z : K} (hz : z ≠ 0) :
    f.rootMultiplicity z < f.natDegree := by
  apply lt_of_le_of_ne (order_le_degree ..)
  intro hh
  have h : f = (X-C z)^f.natDegree := by
    obtain ⟨A,ha,hf',_⟩ := isolate hf z
    have hu := congrArg natDegree hf'
    rw [ha.natDegree_mul ((monic_X_sub_C _).pow _),natDegree_pow,natDegree_X_sub_C,mul_one] at hu
    rw [eq_one_of_monic_natDegree_zero ha (by omega),one_mul,hh] at hf'
    exact hf'
  set n := f.natDegree
  rw [h,sub_eq_add_neg,← map_neg,coeff_X_add_C_pow] at he
  have hn : n ≠ 0 := fun h => hd (by rw [h,Nat.cast_zero])
  have hc (m : ℕ) (hm : m ≠ 0) : m.choose (m-1) = m := by
    cases m with
    | zero => contradiction
    | succ m => exact Nat.choose_succ_self_right m
  rw [hc n hn,show n-(n-1)=1 by omega,pow_one] at he
  exact mul_ne_zero (neg_ne_zero.mpr hz) hd he

namespace Zoom
variable (z : Zoom e P Q b U)
include z

theorem early [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 5]
    (hd : red z.d = 0) :
    ∃ t : E, t ≠ 0 ∧ 0 < (z.F.map red).rootMultiplicity t+(z.G.map red).rootMultiplicity t ∧
      (5*(z.F.map red).rootMultiplicity t)%25 = (4*(z.G.map red).rootMultiplicity t)%25 := by
  let := Good.closed_residue O
  rcases z.active hd with hf|hg
  · rw [← z.first.size,← z.first.monic.natDegree_map red] at hf
    obtain ⟨t,ht,hn⟩ := nonzero_root (z.first.monic.map red) hf
    exact ⟨t,ht,by omega,z.block.outside hd t (.inl ht)⟩
  rw [← z.second.size,← z.second.monic.natDegree_map red] at hg
  obtain ⟨t,ht,hn⟩ := nonzero_root (z.second.monic.map red) hg
  exact ⟨t,ht,by omega,z.block.outside hd t (.inl ht)⟩

theorem rigid [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 5]
    (hc : Centered e P) (hr : Rigid e P.natDegree Q.natDegree) : red z.d ≠ 0 := by
  intro hd
  obtain ⟨t,ht,hn,he⟩ := z.early hd
  have hp := order_le_degree (z.F.map red) t
  have hq := order_le_degree (z.G.map red) t
  rw [z.first.monic.natDegree_map,z.first.size] at hp
  rw [z.second.monic.natDegree_map,z.second.size] at hq
  obtain ⟨h₀,h₁,_⟩ := hr _ _ hp hq hn he
  obtain ⟨h₂,h₃⟩ := hc h₀
  rw [z.first.coeff z.nz,mul_eq_zero] at h₃
  have hv := h₃.resolve_left (pow_ne_zero _ z.nz)
  have hu := centered_bound (z.first.monic.map red) (by
    rw [z.first.monic.natDegree_map,z.first.size]; exact h₂)
    (by rw [z.first.monic.natDegree_map,z.first.size,coeff_map,hv,map_zero]) ht
  rw [z.first.monic.natDegree_map,z.first.size,h₁] at hu
  exact lt_irrefl _ hu

end Zoom

theorem possibilities {r s : ℕ} (hr : r ≤ 9) (hs : s ≤ 14) (hn : 0 < r+s)
    (he : (5*r)%25 = (4*s)%25) :
    (r = 5 ∧ s = 0) ∨ (r = 4 ∧ s = 5) ∨ (r = 9 ∧ s = 5) ∨
    (r = 3 ∧ s = 10) ∨ (r = 8 ∧ s = 10) := by
  have hc : ∀ i : Fin 10, ∀ j : Fin 15, 0 < i.val+j.val →
      (5*i.val)%25 = (4*j.val)%25 →
      (i.val = 5 ∧ j.val = 0) ∨ (i.val = 4 ∧ j.val = 5) ∨ (i.val = 9 ∧ j.val = 5) ∨
      (i.val = 3 ∧ j.val = 10) ∨ (i.val = 8 ∧ j.val = 10) := by decide +kernel
  exact hc ⟨r,by omega⟩ ⟨s,by omega⟩ hn he

theorem fixed_rigid (h : (i = 1 ∧ j = 14) ∨ (i = 2 ∧ j = 9) ∨ (i = 3 ∧ j = 4)) :
    Rigid 1 i j := by
  intro r s hr hs hn he
  have := possibilities (show r ≤ 9 by omega) (show s ≤ 14 by omega) hn he
  omega

theorem moving_rigid (h : (i = 4 ∧ j = 5) ∨ (i = 3 ∧ j = 10)) :
    Rigid 0 i j := by
  intro r s hr hs hn he
  have := possibilities (show r ≤ 9 by omega) (show s ≤ 14 by omega) hn he
  omega

end J2.LogBlock
