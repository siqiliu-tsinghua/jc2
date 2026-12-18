module

public import J2.IntegralAxis.Lower
public import J2.Poles.Unit
public import J2.Residue.Regular
public import J2.Residue.Shifts

/-! # Recovering the original axis after reducing the exterior level -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R : Plane K} {f : K[X]}
    {r s D c γ i : ℕ} {J : K}

def Returns (P Q U V : Plane K) : Prop :=
  ∃ p : K[X], p.eval 0 = 0 ∧
    ∀ {n l m N j : ℕ} {v : K} {G : Plane K}, 0 < m →
      Value (U^n) (G*V^l) m N j v →
      Value (P^n) (subst (x K) (y K+along p) G*Q^l) m N j v

theorem Returns.base (P Q : Plane K) : Returns P Q P Q := by
  refine ⟨0,by simp,?_⟩
  intro _ _ _ _ _ _ _ _ h
  simpa using h

theorem Returns.step (z : K) (hi : 0 < i) (h : Returns P Q U V) :
    Returns P Q (subst (x K) (shiftY i z) U) (subst (x K) (shiftY i z) V) := by
  obtain ⟨p,hp,t⟩ := h
  refine ⟨p-C z*X^i,by simp [hp,hi.ne'],?_⟩
  intro n l m N j v G hm g
  have hb := g.shift hm hi (-z)
  have he (S : Plane K) : subst (x K) (shiftY i (-z)) (subst (x K) (shiftY i z) S) = S := by
    rw [subst_subst,subst_x,show subst (x K) (shiftY i (-z)) (shiftY i z) = y K by
      simp only [shiftY,map_add,map_mul,map_pow,subst_y,subst_C,subst_x,map_neg,neg_mul,
        add_assoc,neg_add_cancel,add_zero],subst_id]
  rw [map_mul,map_pow,map_pow,he U,he V] at hb
  have ht := t hm hb
  rw [subst_subst,subst_x] at ht
  have hs : subst (x K) (y K+along p) (shiftY i (-z)) = y K+along (p-C z*X^i) := by
    simp only [shiftY,map_add,map_neg,map_pow,map_mul,map_sub,subst_x,subst_y,subst_C,along_C,along_X]
    ring
  rwa [hs] at ht

variable [CharZero K] [IsAlgClosed K]

theorem unit_preserving (h : Data r s D c D γ P Q R f J) (hγ : 1 ≤ γ) (hc : 1 < c)
    (ht : 0 < f.rootMultiplicity 0) (hz : f.rootMultiplicity 0 < D)
    (hd : Nat.Coprime D c) :
    ∃ U V S, Data r s D c D 1 U V S f J ∧ Returns P Q U V := by
  have hm := Nat.mul_pos (Nat.zero_lt_of_lt h.left) h.dp
  have hu := IntegralAxis.upper h.toFace hc ht hz hd
  obtain ⟨U,V,back,g,_,_,hp,hq⟩ := hu.lower_preserving (Returns P Q)
    (fun z hi => Returns.step z (by omega)) (Returns.base P Q) hγ h.table.first
    (w := axis 1) (by simp [axis]) h.table.monic.bound
    (h.table.second.axis_of_level (by omega))
  have hU : MonicY U (r*D) :=
    ⟨hp.axis_of_level (by decide), Double.monic_slice hp g.first h.monic h.degree⟩
  obtain ⟨S,hS⟩ := Residue.table hU hm (by decide : 0 < 1) hp (n := s*D) hq
  exact ⟨U,V,S,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,g.first,g.second,
    h.jn,by simpa only [mul_one,← add_mul] using g.equation,hS⟩,back⟩

end J2.Poles
