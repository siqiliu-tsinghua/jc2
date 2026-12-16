module

public import J2.CommonRow.Light
public import J2.Local.Right

/-! # Integral light arcs constrained by the common index -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V T : Plane K} {f g h : K[X]} {z w J : K}
    {r s D B n i k c a b d j N : ℕ}

/-- A proper split needs an integral pole and a nonzero orbit.
The orders at both centres obey the same divisibility constraint. -/
theorem Index.light_arc {L : ℕ}
    (hi : Index r s D ((r+s)*D-c) P Q f i) (hlt : i < (r+s)*D-c)
    (h : Face r s D c B P Q f J) (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (hd : D = L*k) (hc : c < L)
    (test : ∀ a b m t : ℕ, 0 < b → b*c < a → a < b*L →
      0 < m → m < r*k → r*D ∣ i*m → 0 < t → b*t ≤ r*k → r*D ∣ i*t →
      b*(r*D)-a*(r*k) ∣ (a-b*c)*m → False) :
    ∃ p : K[X], p.eval 0 = z ∧ Light.Deep L (r*D) (translateY p P) ∧
      Light.Deep L (s*D) (translateY p Q) := by
  have hr := Nat.zero_lt_of_lt h.left
  have hm := Nat.mul_pos hr hk
  have hE := Nat.mul_pos hr h.dp
  have hd₁ : r*D = L*(r*k) := by rw [hd]; ring
  have hd₂ : s*D = L*(s*k) := by rw [hd]; ring
  have hn : c*(r*k) < r*D := hd₁.symm ▸ Nat.mul_lt_mul_of_pos_right hc hm
  have hb₀ : r*D+s*D < (r+s)*D-c+L := by rw [add_mul]; omega
  suffices ∀ (p : K[X]) (l : ℕ), p.eval 0 = z →
      (∀ a b : ℕ, 0 < a → 0 < b → Wide (front (translateY p P) (r*k) a b) → b*l < a) →
      ∃ p : K[X], p.eval 0 = z ∧ Light.Deep L (r*D) (translateY p P) ∧
        Light.Deep L (s*D) (translateY p Q) from
    this (C z) 0 (by simp) (by simp; intros; assumption)
  intro p l he hv
  induction hd' : L-l using Nat.strong_induction_on generalizing l p with
  | h n ih =>
    have hu := arc_starts h.first h.monic.ne_zero hz he
    have hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (translateY p P) (translateY p Q) =
        x K^((r+s)*D-c)*MvPolynomial.C J := by
      rw [translateY,localJac_subst_y,h.equation]
      simp [along_dy,y,mul_comm]
    have hj' := hj
    rw [add_mul] at hj'
    have hJ : (border (MvPolynomial.C J : Plane K)).eval 0 ≠ 0 := by simpa using h.jn
    obtain ⟨a,b,ha,hb,hl,hw,hr'⟩ := slope hu hm hE
    rcases hl.eq_or_lt with hq|cut
    · have ht : Light.Deep L (r*D) (translateY p P) := by
        have hx : a = b*L := Nat.eq_of_mul_eq_mul_right hm (by rw [hq,hd₁,mul_assoc])
        have hs := weaken (u := L) (v := 1) hw hb (by rw [hx,one_mul,mul_comm])
        rw [Nat.cast_one,← Nat.cast_mul,← hd₁] at hs
        exact hs
      exact ⟨p,he,ht,Light.unit_companion hu hm hd₁ hc hj' hJ ht⟩
    have ht : a < b*L := Nat.lt_of_mul_lt_mul_right (by rw [mul_assoc,← hd₁]; exact cut)
    obtain ⟨hco,hwide⟩ := hr' cut
    have hs : Split (translateY p P) (translateY p P) (front (translateY p P) (r*k) a b)
        1 1 (r*k) a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨v,hv'⟩ := GD.unit_full_of hs hu hw hm ha hb cut hn hj' hJ (by
      intro hgt w hw₁ hw₂ hdv
      have hq := (MomentLimit.joint_front_at hu (arc_starts h.second h.monic.ne_zero hz he)
        hm hd₁ hd₂ hb₀ hj hJ ha hb cut hw).1
      have hlt' : a*k < b*D := by rw [hd,← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right ht hk
      have ho := hi.light_order hlt h hz hk he ha hb (Nat.add_sub_of_le hlt'.le).symm
        (Nat.sub_pos_of_lt hlt') hgt hw hq
      have h₀ := hs.col_ne hb
      have hdg := hs.degree hb
      have hw₀ := lt_of_le_of_ne (order_le_degree (col (front (translateY p P) (r*k) a b)) 0)
        (fun eq => hs.nonzero_center hb (eq.trans hdg) rfl)
      obtain ⟨u,_,hu',hbu⟩ := (hs.column_gaps hco).order_at_zero h₀ hw₀
      rw [hdg] at hbu
      exact test a b _ _ hb hgt ht hw₁ hw₂ (ho w) hu' (by omega) (ho u) hdv)
    have heq := hs.integer hb hco hm hv'
    subst b
    have h₁ := hv a 1 ha hb hwide
    rw [one_mul] at ht h₁
    refine ih (L-a) (by omega) (C v*X^a+p) a (by simp [ha.ne',he]) ?_ rfl
    intro a' b' ha' hb' hh
    have h₀ : translateY (C v*X^a+p) P = subst (x K) (shiftY a v) (translateY p P) := by
      simp [translateY,subst_subst,subst_along,shiftY,add_assoc]
    rw [h₀] at hh
    obtain ⟨hb₁,hh₁⟩ := shiftY_front hw v
    exact hh.after ha' hb' hb₁ (hh₁.symm ▸ hs.translate hv')

end J2.CommonRow
