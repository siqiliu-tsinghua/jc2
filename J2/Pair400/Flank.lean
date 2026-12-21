module

public import J2.Pair400.Cube

/-! # 两端同时提升到第十阶 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open GD
variable {D A B L M : K[X]} {W : Plane K}
local notation "MC" => MvPolynomial.C

structure Flank (P : Plane K) (a c : K) (A : K[X]) : Prop where
  band : Band 3 P
  edge : Edge 3 P a c
  depth : ∃ D, Depth a D (bend 3 P)
  unit : a ≠ 0
  lead : A.eval 0 = a
  base : X^10 ∣ slice (bend 3 P) 0-C c*A^3

def reverseAt (r : ℕ) (P : Plane K) := reindex (dir 1 1) (↑(10*r:ℕ)) 1 P

theorem Band.reverse (h : Band r P) (hq : reverseAt r P = Q) : reverseAt r Q = P := by
  rw [← hq,reverseAt,reverseAt,h.cap.invert_twice]

theorem Flank.start (h : Flank P a c A) (hb : B.eval 0 = 1) (L : K[X]) :
    x K^1 ∣ bend 3 P-model c A B L := by
  rw [pow_one]
  apply x_dvd
  rw [map_sub,model,map_mul,map_pow,border_C,core_border h.lead hb,sub_eq_zero]
  ext j
  rw [← slice_border,← coeff_zero_eq_eval_zero,coeff_C_mul]
  exact h.band.read h.edge j

theorem Band.upper_error (h : Band 3 P) (hq : reverseAt 3 P = Q)
    (hh : x K^n ∣ bend 3 Q-model c L B A) (hj : 3 < j) :
    X^(n+1) ∣ slice (bend 3 P-model c A B L) j := by
  rw [slice_sub]
  by_cases hk : 6 < j
  · rw [cube_high _ _ _ _ hk,h.high.slice_zero (by omega),sub_zero]
    exact dvd_zero _
  have hi : 6-j < 3 := by omega
  have hs := h.mirror hi.le
  unfold reverseAt at hq
  rw [hq,show 2*3-(6-j) = j by omega] at hs
  have ht := cube_mirror c A B L hi
  rw [show 6-(6-j) = j by omega] at ht
  rw [hs,ht,← mul_sub,pow_succ']
  have hv := dv_slice hh (6-j)
  rw [slice_sub] at hv
  exact mul_dvd_mul (dvd_pow_self _ (by omega)) hv

theorem Flank.step [CharZero K] (h : Flank P a c A) (hq : reverseAt 3 P = Q)
    (hc : c ≠ 0) (hb : B.eval 0 = 1)
    (hm : X^10 ∣ slice (bend 3 P) 3-C c*middle A B L)
    (hn : 1 ≤ n) (hk : n < 10)
    (hp : x K^n ∣ bend 3 P-model c A B L)
    (hh : x K^n ∣ bend 3 Q-model c L B A) :
    x K^(n+1) ∣ bend 3 P-model c A B L := by
  obtain ⟨D,hd⟩ := h.depth
  have hu : D.eval 0 ≠ 0 := by rw [hd.initial]; exact neg_ne_zero.mpr h.unit
  obtain ⟨h₀,h₁⟩ := hd.improve hc (core_border h.lead hb L) hn hk hp
  apply dv_short (P := bend 3 P-model c A B L) hu h₀ h₁
  intro j hj hj'
  by_cases hj₃ : 3 < j
  · exact h.band.upper_error hq hh hj₃
  apply (pow_dvd_pow X (show n+1 ≤ 10 by omega)).trans
  rcases show j = 0 ∨ j = 3 by omega with rfl|rfl
  · rw [slice_sub,show slice (model c A B L) 0 = C c*A^3 by norm_num [cube_rows]]
    exact h.base
  rw [slice_sub,cube_mid]
  exact hm
theorem Flank.both [CharZero K] (h : Flank P a c A) (g : Flank Q b c L)
    (hq : reverseAt 3 P = Q) (hc : c ≠ 0) :
    ∃ B, x K^10 ∣ bend 3 P-model c A B L ∧ x K^10 ∣ bend 3 Q-model c L B A := by
  have h₀ := h.band.read_top h.edge
  rw [coeff_zero_eq_eval_zero] at h₀
  obtain ⟨B,hb,hm⟩ := middle_root hc h₀ A L 10
  have hm' : X^10 ∣ slice (bend 3 Q) 3-C c*middle L B A := by
    have hs := h.band.same_top
    change slice (bend 3 P) 3 = slice (bend 3 (reverseAt 3 P)) 3 at hs
    rw [hq] at hs
    rw [← hs,middle_swap]
    exact hm
  have lift (n : ℕ) (hn : 1 ≤ n) (hk : n ≤ 10) :
      x K^n ∣ bend 3 P-model c A B L ∧ x K^n ∣ bend 3 Q-model c L B A := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨h.start hb _,g.start hb _⟩
    | succ n hn ih =>
      obtain ⟨hp,hh⟩ := ih (by omega)
      exact ⟨h.step hq hc hb hm hn hk hp hh,
        g.step (h.band.reverse hq) hc hb hm' hn hk hh hp⟩
  exact ⟨B,lift 10 (by decide) (by decide)⟩

end J2.Pair400
