module

public import J2.Seven360.Fourth.Joint

/-! # Symmetry of the tangents from the quadratic moment -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


theorem Joint.symmetry (g : Joint P Q Z z A B D) (t : Turn P Q r u v)
    (h : Sites 20 U V f J {z,-z} M) (hz : z ≠ -z) (c : Grid U V Z {z,-z}) :
    u+v = 0 := by
  have h₀ : measure Z z 1 4 = 0 := by
    apply g.small (W := 1) (j := 0) (by simp) (by decide)
    simpa [test] using t.silent z (i := 0) (j := 0) (k := 0) (by decide) (by decide) (by decide)
  have hv := first_moment h hz c h₀
  have h₂ := g.small (test_zero z (u+v) (r*(u-v)) (r^2)) (by decide)
    (t.silent z (i := 0) (j := 0) (k := 1) (by decide) (by decide) (by decide))
  obtain ⟨F,N,H,L,q⟩ := rows c h
  rw [base_pair hz] at q
  have hl : measure Z z (probe z (r*(u-v)) (r^2) 0 1) 4 = 0 :=
    (chosen_zero hz h c _ _ q.lead).2 1 (by decide)
  rw [measure_add,hl,zero_add,neg_mul,neg_eq_zero] at h₂
  exact (mul_eq_zero.mp h₂).resolve_right hv

theorem Joint.shifted (g : Joint P Q Z z A B D) (t : Turn P Q r u v)
    (h : u+v = 0) : Shifted Z z (r*(u-v)) (r^2) A B D := by
  intro i j k hi hj he hd
  have ht := t.silent z hi (j := j) (k := k) (by omega) hd
  rw [h] at ht
  have hh := g hi hd (test_zoom _ _ _ _ _) ht
  rw [observed,hh,at_test,at_test]

theorem conclusion (p : Exterior P Q) (hd : (slice P 47).natDegree ≤ 1) (s : Satellite P Q A)
    (t : InnerMap P Q U V α β) (hz : z ≠ -z) (h : Sites 20 U V f J {z,-z} M) : False := by
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨B,D,g⟩ := joint t s p h hz c
  by_cases hp : Bound (dir 1 1) P 48
  · exact inside (b := 0) (c := 0) h hz c s.ne (.inl (g.regular p hp))
  obtain ⟨r,u,v,r'⟩ := turn p hd (start t s h hz c) hp
  exact inside h hz c s.ne (.inr (g.shifted r' (g.symmetry r' h hz c)))

end Fourth

end J2.Seven360
