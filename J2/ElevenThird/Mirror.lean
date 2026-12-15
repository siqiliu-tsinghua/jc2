module

public import J2.ElevenThird.Reduction
public import J2.ElevenFive.Ordinary

/-! # Checked reversal of the coefficient tables -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial Check.Filtered GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


local notation "rep" => Check.Filtered.row

structure Face where
  A : Code
  P : Code
  N : Code
  H : Code

def mirror (m n : ℕ) (s t : Code) : Bool :=
  (List.range (n+1)).all fun i =>
    Form.check 29 1 0 (Form.project i t - if n-i ≤ m then Form.project (n-i) s else 0)

def matchRows (t : Test) (r : Face) :=
  mirror 11 12 t.F r.A && mirror 12 12 t.P r.P &&
  mirror 25 28 t.N r.N && mirror 26 28 t.W r.H

variable [CharP K 29] {e : Point K} {s t : Code}

theorem mirror_ok (hz : e.z^1 = 0) (hm : m ≤ n) (hc : mirror m n s t = true) :
    reflect n (rep e m s) = rep e n t := by
  ext i
  by_cases hi : i ≤ n
  · have hx := List.all_eq_true.mp hc i (List.mem_range.mpr (by omega))
    have hh := Form.eq_zero (by decide : 0 < 29) (by decide) hz hx
    rw [coeff_reflect,revAt_le hi]
    rw [Form.run_sub,Form.run_project _ _ hi,sub_eq_zero] at hh
    split at hh
    · rename_i h
      rw [Form.run_project _ _ h] at hh
      exact (C_injective hh).symm
    rename_i h
    rw [Form.run_ofNat,Nat.cast_zero,C_eq_zero] at hh
    rw [hh,coeff_eq_zero_of_natDegree_lt ((bound e m s).trans_lt (by omega))]
  rw [coeff_eq_zero_of_natDegree_lt
    ((rev_le ((bound e m s).trans hm)).trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((bound e n t).trans_lt (by omega))]

theorem face_necessary {r : Face} {l : Test} (hz : e.z^1 = 0) (h : matchRows l r = true)
    (h₀ : Necessary (rep e 11 l.F) (rep e 12 l.P) (rep e 25 l.N) (rep e 26 l.W) c d) :
    (rep e 12 r.A).natDegree = 12 ∧ ∃ B : K[X], B.natDegree = 20 ∧
    Source (rep e 12 r.A) B
      (5*target (rep e 12 r.A) (rep e 12 r.P) (rep e 28 r.N) (rep e 28 r.H) c d) := by
  simp only [matchRows,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  rwa [Necessary,mirror_ok hz (by decide) h₁,mirror_ok hz (by decide) h₂,
    mirror_ok hz (by decide) h₃,mirror_ok hz (by decide) h₄] at h₀

end J2.ElevenThird
