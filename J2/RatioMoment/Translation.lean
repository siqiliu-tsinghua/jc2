module

public import J2.RatioMoment.Zoom
public import J2.Residue.Linear

/-! # Local moments are invariant through earlier integral translations -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Cluster

variable {K : Type*} [Field K] {P Q U V G H : Plane K}
    {m n N i j k p q r s c : ℕ} {v z : K}

open scoped Classical

/-- All tests at the earlier indices vanish at this pole. -/
structure Before (P Q : Plane K) (m N i : ℕ) : Prop where
  base : ∀ d : ℕ, ∃ v, Value P (y K^d*Q) m N 0 v
  zero : ∀ j < i, ∀ d : ℕ, Value P (y K^d*Q) m N j 0

theorem before [IsAlgClosed K] (h : ∀ j < i, Quiet P Q N j)
    (hm : 0 < m) (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hn : 0 < N) (hk : 0 < k) (ho : (border P).rootMultiplicity z = k) :
    Before (center z P) (center z Q) k N i := by
  refine ⟨?_,fun j hj => (h j hj).at_order hp ho hk⟩
  intro d
  have hr (t : ℕ) : ∃ v, Probe P (y K^t*Q) (border P) m N 0 v := by
    obtain ⟨B,R,h,h'⟩ := prepared hp hd hm hn (y K^t*Q)
    exact ⟨_,_,_,h,h',rfl⟩
  choose b hh using hr
  obtain ⟨a,ha⟩ := readings (d := d) (fun t _ => hh t) hm hn
  rw [← ho]
  exact ⟨_,ha z ((GD.root_mem hp.ne_zero).mpr (by omega)) d le_rfl⟩

namespace Before

theorem positive (h : Before P Q m N i) (G : Plane K) (hn : 0 < n) (d : ℕ) :
    Value P (x K^n*(G*(y K^d*Q))) m N i 0 := by
  induction G using MvPolynomial.induction_on generalizing n d with
  | C a =>
    rw [mul_left_comm]
    by_cases hi : n ≤ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
      simpa using (h.zero j (by omega) d).pad a n
    obtain ⟨_,B,R,hw,hb,_⟩ := h.base d
    obtain ⟨V,H,Z,T,hc,hp,hq⟩ := hw.data
    have he : Value P (x K^n*(y K^d*Q)) m N i 0 :=
      ⟨B,x K^n*R,⟨hw.monic,low_pad hw.low _,V,x K^n*H,Z,x K^n*T,hc,hp,
        by linear_combination x K^n*hq⟩,hb,entry_x_pow_mul (lt_of_not_ge hi) _ _⟩
    simpa using he.pad a 0
  | add A B h₁ h₂ =>
    rw [add_mul,mul_add]
    simpa using (h₁ hn d).add (h₂ hn d)
  | mul_X A t ih =>
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · change Value P (x K^n*(A*x K*(y K^d*Q))) _ _ _ _
      rw [mul_comm A,mul_assoc (x K),← mul_assoc,← pow_succ]
      exact ih (by omega) d
    change Value P (x K^n*(A*y K*(y K^d*Q))) _ _ _ _
    rw [mul_assoc A,← mul_assoc (y K),← pow_succ']
    exact ih hn (d+1)

theorem congr (h : Before P Q m N i) (hv : Value P (G*Q) m N i v)
    (he : border H = border G) : Value P (H*Q) m N i v := by
  obtain ⟨T,hT⟩ := x_dvd (P := H-G) (by rw [map_sub,he,sub_self])
  have ht := h.positive T (by decide : 0 < 1) 0
  rw [pow_one,pow_zero,one_mul,← mul_assoc,← hT] at ht
  simpa only [← add_mul,sub_add_cancel,zero_add] using ht.add hv

end Before

/-- Pull the desired weight back along the shifts. The lower moments
kill the difference from the original weight before any shift is made. -/
theorem Before.through (h : Before (P^p) (Q^q) m N i) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) (hv : Value (P^p) (G*Q^q) m N i v)
    (he : border H = border G) : Value (U^p) (H*V^q) m N i v := by
  induction path generalizing H with
  | refl => exact h.congr hv he
  | @push U V A a z _ t _ _ _ ih =>
    have hh : border (subst (x K) (shiftY a (-z)) H) = border G := by
      rw [border_subst]
      simp [shiftY,t.ap.ne',he]
    have ht := (ih hh).shift hm t.ap z
    have h₁ : subst (x K) (shiftY a z) (shiftY a (-z)) = y K := by
      simp [shiftY]
    simpa only [map_pow,map_mul,subst_subst,subst_x,h₁,subst_id] using ht

theorem Before.move (h : Before (P^p) Q m N i) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) (hv : Value (P^p) (G*Q) m N i v) :
    Value (U^p) (G*V) m N i v := by
  simpa only [pow_one] using Before.through (q := 1) (by rwa [pow_one]) hm path
    (G := G) (H := G) (v := v) (by rwa [pow_one]) rfl

end J2.RatioMoment
