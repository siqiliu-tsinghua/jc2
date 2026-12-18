module

public import J2.Seven360.Side.Passage
public import J2.RationalMinors.Shift

/-! # Exact orders on the moving sevenfold centre -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors Hankel

variable {α β : K}

theorem inner (h : Sites 12 U V f J {z} M)
    (t : AtIndex U (vertical ((X-C z)^j)*V) 24 100 i a) (hj : j ≤ 2) :
    (2*i < 8+j → a = 0) ∧ (2*i = 8+j → a ≠ 0) := by
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨B,R,p,rfl⟩ := t
  have ht : Read U (vertical ((X-C z)^j)*V) B 24 100 (slice R 23) := ⟨_,p,rfl⟩
  have hz : z ∈ ({z} : Finset K) := by simp
  have hr := c.edge h (k := 6) (by simp) (n := 100) (by decide) hz ht
    (l := j) (by omega) (by simp [nodes])
  have hx : (expand K 2 (slice R 23)).coeff (2*i) = entry R i 23 := by
    rw [Nat.mul_comm,coeff_expand_mul (by decide : 0 < 2),slice_coeff]
  change (2*i < 8+j → entry R i 23 = 0) ∧ (2*i = 8+j → entry R i 23 ≠ 0)
  refine ⟨fun hlt => hx.symm.trans (hr.smaller hlt).coeff,fun he => ?_⟩
  rw [← hx,he,hr.coeff]
  have ha := c.angular h hz (a := 1) one_ne_zero
  rw [nodes_derivative hz,show nodes (({z} : Finset K).erase z) = 1 by simp [nodes],eval_one]
  rcases show j = 0 ∨ j = 2 by omega with rfl|rfl
  · exact ha.1
  exact ha.2.1

theorem inner_at (h : Sites 12 U V f J {z} M)
    (p : Passage P Q U V 12 3 35 α β)
    (t : Read P ((y K-MvPolynomial.C z*x K)^j*Q) T 48 400 A)
    (hj : j ≤ 2) (hk : k ≤ 5) (hkj : 2*(k-1) < 8+j)
    (he : i = 13+j+3*k) :
    X^i ∣ A ∧ (2*k = 8+j → A.coeff i ≠ 0) := by
  have hd : (border U).natDegree = 24 := by rw [h.first,natDegree_pow,h.degree]
  have hm : (border U).Monic := by rw [h.first]; exact h.monic.pow _
  obtain ⟨R,hR,rfl⟩ := t
  have ha (i : ℕ) : AtIndex P ((y K-MvPolynomial.C z*x K)^j*Q) 48 400 i
      ((slice R (48-1)).coeff i) := ⟨T,R,hR,(slice_coeff ..).symm⟩
  constructor
  · refine X_pow_dvd_iff.mpr fun l hl => ?_
    by_contra hn
    obtain ⟨hh,hu⟩ := p.drop (ha l) (by omega) (by omega) (.inl hn)
    apply mul_ne_zero (div_ne_zero p.unit' p.unit) hn
    apply hu.below (by decide) (by decide) (k := k) (by omega) (by omega) hm hd
    intro B S hS n hn'
    exact (inner h ⟨B,S,hS,rfl⟩ hj).1 (by omega)
  intro hk'
  have hu := (p.drop (ha i) (by omega) (by omega) (.inr (by omega))).2
  rw [show i-(12+1+j) = 3*k by omega] at hu
  obtain ⟨B,S,hS,_,hv⟩ := hu.unramify (by decide) (by decide) (by omega) hm hd
  exact right_ne_zero_of_mul ((inner h ⟨B,S,hS,hv⟩ hj).2 hk')

end Side

end J2.Seven360
