module

public import J2.Twelve400.ElevenSignal
public import J2.Twelve400.EightSignal
public import J2.Fourteen400.Moment

/-! # The two large denominators at the twelvefold site -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem on_grid {p : ℕ} (h : Bound (inward m n) P (-((↑m:ℤ)*p))) (a : K) :
    Grid (MvPolynomial.C a*focus m n p P) m n (-((↑m:ℤ)*p)) := by
  have hg := (grid_one P).zero_child (a := m) (b := n) h
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at hg
  have he := (grid_C a m n).mul hg
  simpa [centerFace,focus] using he

omit [CharZero K] [IsAlgClosed K] in
theorem leading (t : Tie P Q 3 4 12 m n) (h : (m = 13 ∧ n = 8) ∨ (m = 18 ∧ n = 11))
    (hs : Value P (y K*Q) 36 1024 23 0 → False)
    (hv : Value P (y K^j*Q) 36 1024 i v)
    (hi : i ≤ 21+2*j) (hj : j ≤ 2) (hl : i ≤ 24) :
    v = 0 ↔ ¬(i = 23 ∧ j = 1) := by
  by_cases h₁ : i = 23 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := h₁
    simp only [and_self,not_true_eq_false,iff_false]
    rintro rfl
    rw [pow_one] at hv
    exact hs hv
  have hh := ((bound_y K (inward m n)).pow j).mul t.second
  have hz := hv.early (by decide) t.ap t.bp t.first (n := j+48)
    (hh.mono (by rw [inward_one];push_cast;exact le_of_eq (by ring)))
    (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
    (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
  exact iff_of_true hz h₁

set_option maxRecDepth 4096 in
omit [CharZero K] [IsAlgClosed K] in
private theorem pass (t : Tie P Q 3 4 12 m n)
    (hv : Value P (y K*Q) 36 1024 23 0)
    (he : k+m*14 = n*23) (hs : m*(36+48+1)+256 ≤ n*1024)
    (ha : a ≠ 0) (b : K) :
    AtIndex (MvPolynomial.C a*focus m n 36 P)
      (y K*(MvPolynomial.C b*focus m n 48 Q)) 36 256 k 0 := by
  have hv' : Value P (y K^1*Q^1) 36 1024 23 0 := by rw [pow_one,pow_one];exact hv
  have h := hv'.weighted_child (j := k) (M := 256) (by decide) t.ap t.bp t.first t.second
    (by omega) (by omega)
  rw [pow_one,pow_one] at h
  rw [mul_left_comm]
  simpa only [mul_zero] using h.scale ha b

theorem eight (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 12) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4)
    (g : Chart P Q 3 4 20 4 12) (t : Tie P Q 3 4 12 13 8)
    (u : Cut 3 4 20 4 12 13 8 4 19) (w : Split P Q H 3 4 12 13 8)
    (ho : Orbits (unitLeading (col H)) l 8 4) (hL : Opposite.masses l = [1]) : False := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child g t u w
  apply Fourteen400.impossible_of_leading (by decide) (by decide)
    (leading t (by simp) ?_) h hz hl
  exact fun hv => eight_signal hf ho hL (on_grid t.first a) (on_grid t.second b)
    (pass t hv rfl (by decide) ha b)

theorem eleven (h : Data 3 4 20 4 20 6 P Q R f J)
    (hz : f.rootMultiplicity 0 = 12) (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4)
    (g : Chart P Q 3 4 20 4 12) (t : Tie P Q 3 4 12 18 11)
    (u : Cut 3 4 20 4 12 18 11 4 26) (w : Split P Q H 3 4 12 18 11)
    (ho : Orbits (unitLeading (col H)) l 11 1) (hL : Opposite.masses l = [1]) : False := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child g t u w
  apply Fourteen400.impossible_of_leading (by decide) (by decide)
    (leading t (by simp) ?_) h hz hl
  exact fun hv => eleven_signal hf ho (by rw [← Opposite.masses_total,hL]; rfl)
    (on_grid t.first a) (pass t hv rfl (by decide) ha b)

end J2.Twelve400
