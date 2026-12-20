module

public import J2.ThreeEightyNine.TwoDepth

/-! # Ruling out intermediate splits between 3/2 and 2 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

namespace Region

omit [CharZero K] [IsAlgClosed K] in
theorem after_half (hp : Bound (inward 3 2) P (-72))
    (hi : 0 < i) (hj : 0 < j) (hw : Wide (front P 24 i j)) : 3*j ≤ 2*i := by
  by_contra! hlt
  apply hw.not_mono (i:=0) (j:=24)
  apply monoAt_of_unique hw.ne
  intro m hm
  have hh := inward_term hm
  have hy := inward_term_le hi hm
  have he : j*m 0 = i*(24-m 1) := by rw [Nat.mul_sub]; omega
  have hv := hp m (mem_face_iff.mp hm).1
  rw [wt_inward] at hv
  have h₁ : m 1 = 24 := by
    by_contra ht
    have hx := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 24-m 1 by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc,← he] at hx
    have h₀ := Nat.mul_le_mul_left j (show 3*(24-m 1) ≤ 2*m 0 by omega)
    rw [Nat.mul_left_comm j 3,Nat.mul_left_comm j 2] at h₀
    omega
  rw [h₁,Nat.sub_self,mul_zero] at he
  have h₀ := (mul_eq_zero.mp he).resolve_left hj.ne'
  exact exp_ext (by simpa using h₀) (by simpa using h₁)

theorem child_cap (h : Region P 24) (hi : 0 < i) (hj : 1 < j) (hc : i.Coprime j)
    (he : i*24 < j*54) (hp : Bound (inward i j) P (-((i:ℤ)*24)))
    (hw : Wide (front P 24 i j)) (z : K)
    (hm : (border (reindex (inward i j) (-((i:ℤ)*24)) 1 P)).rootMultiplicity z = k) :
    6 ∣ k ∧ (6*j+k ≤ 24 ∨ j*k ≤ 24) := by
  have ho := h.cut hi (by omega) hc he hp hw fun _ he' =>
    hj.ne' ((h.split hi hw).integer (by omega) hc h.positive he')
  have hh := (ho.2 z).2
  rw [← hm]
  refine ⟨?_,hh⟩
  rw [hp.border_reindex]
  exact h.orders hi (by omega) he hp z

theorem unsplit (h : Region P 24) (hs : PowerSource P Q 54 774 (-3))
    (ht : Value P Q 24 3000 723 v) (hv : v ≠ 0) (hp : Bound (inward 3 2) P (-72))
    (hn : ¬ Wide (front P 24 3 2)) : Bound (inward 2 1) P (-48) := by
  obtain ⟨i,j,hi,hj,he,hb,hw⟩ := slope h.start h.positive (by decide : 0 < 54)
  by_cases hd : 2*j ≤ i
  · exact weaken (u:=2) (v:=1) hb hj (by omega)
  obtain ⟨hc,hw⟩ := hw (by omega)
  have ha := after_half hp hi hj hw
  have hj' : 1 < j := by omega
  have hsize := (h.fractional hi hj' hc (by omega) hb hw).size
  obtain ⟨w,k,hk,_,hm,hk'⟩ := ht.delay (n:=5000) hv (by decide) hs (by decide)
    hi hj (by omega) hb (by omega) (by omega)
  have hcap := (h.child_cap hi hj' hc (by omega) hb hw w hm).2
  have : (i = 3 ∧ j = 2) ∨ (i = 5 ∧ j = 3) ∨ (i = 6 ∧ j = 4) ∨
      (i = 7 ∧ j = 4) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hn hw).elim
  · norm_num at hk' hcap; omega
  · exact (absurd hc (by decide))
  · norm_num at hk' hcap; omega

end Region

end J2.ThreeEightyNine.Eights
