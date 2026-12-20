module

public import J2.ThreeEightyNine.TwoLine

/-! # Comparing a leading exterior term with the order-723 seed -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem Tested.sub (h : Tested P Q 2 G i u) (k : Tested P Q 2 H i v) :
    Tested P Q 2 (G-H) i (u-v) := by
  simpa only [sub_eq_add_neg,map_neg,map_one,neg_mul,one_mul] using h.add (k.scale (-1))

namespace Twin

theorem local_zero (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hz : z^2 = A) (hr : r ≤ 27)
    (ht : Tested P Q 2 G (723+r) v) (ht' : Tested P Q 2 (line2 b*G) (723+r) 0)
    (h₀ : Van (r+1) (mid b G))
    (hd : ∀ s, s^2 = A → Van (2*r) ((a s).view s G))
    (hs : ∀ s, s^2 = A → (a s).w = 0 → Van (2*r-2) ((a s).side s G))
    (hw : Van (2*r+(a z).gap) ((a z).view z G)) : v = 0 := by
  have hh := ht'.add (ht.scale z)
  rw [← add_mul,zero_add] at hh
  have hn : z ≠ 0 := fun he => g.ne (by rw [← hz,he]; simp)
  apply (mul_eq_zero.mp (g.vanish h hh (by omega) ?_ ?_)).resolve_left hn
  · rw [map_mul]
    exact (h₀.low (by omega)).left _
  intro s he
  apply Arc.clear
  · rw [map_mul,map_add,Arc.view_C]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hz.symm) with rfl|rfl
    · exact hw.left _
    have hm := (a (-z)).line (-z) b
    have hu : Van 2 ((a (-z)).view (-z) (line2 b)+MvPolynomial.C z) := by
      simpa using hm.rest
    exact ((hu.mul (hd _ he)).low (by have := (a (-z)).two; omega))
  intro hc
  rw [map_mul]
  exact (hs _ he hc).left _

theorem compare_term (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hz : z^2 = A) (hr : r ≤ 27)
    (ht : Tested P Q 2 G (723+r) 0) (ht' : Tested P Q 2 (line2 b*G) (723+r) 0)
    (h₀ : Van (r+1) (mid b G))
    (hd : ∀ s, s^2 = A → Van (2*r) ((a s).view s G))
    (hs : ∀ s, s^2 = A → (a s).w = 0 → Van (2*r-2) ((a s).side s G))
    (hw : Term (2*r) (a z).gap ((a z).view z G) u) : u = 0 := by
  let t := u/A
  let D := MvPolynomial.C t * (x K^r * line2 b^2)
  have hx := (Jet.line b).sq.base g (l:=723) (by decide)
  rw [g.line_moment] at hx
  have hy := (Jet.line b).cube.beside g (l:=723) (by decide) (by decide)
  have hx' := ht.sub (hx.pad t r)
  have hy' : Tested P Q 2 (line2 b*(G-D)) (723+r) 0 := by
    have hh := ht'.sub (hy.pad t r)
    rw [mul_zero,sub_zero] at hh
    convert hh using 1
    unfold D
    ring
  have hc (s : K) : Term (2*r) (a s).gap ((a s).view s D) (t*s^2) := by
    unfold D
    rw [map_mul,map_mul,map_pow,map_pow,Arc.view_C,Arc.view_x,← pow_mul]
    simpa only [zero_add,add_zero,one_mul] using (Term.coeff t (a s).gap).mul
      ((Term.xpow (K:=K) (2*r) (a s).gap).mul (((a s).line s b).sq.low (a s).two))
  have he : 0-t*entry (T 2) 3 65 = 0 := by
    apply g.local_zero h hz hr hx' hy'
    · change Van _ (mid b (G-D))
      unfold D
      rw [map_sub,map_mul,map_mul,map_pow,map_pow,mid_line]
      have hv : Van r ((mid b (x K))^r) := by rw [mid,subst_x]; exact Van.pure _
      exact h₀.sub (((hv.mul (((Van.pure 3).right (y K)).pow 2)).left _).low (by omega))
    · intro s he
      rw [map_sub]
      exact (hd s he).sub (hc s).order
    · intro s he hs'
      rw [map_sub,map_mul,map_mul,map_pow,Arc.side_x,← pow_mul]
      exact (hs s he hs').sub ((((Van.pure (2*r)).right _).left _).low (by omega))
    rw [map_sub]
    have hd' := hc z
    rw [hz,show t*A = u from div_mul_cancel₀ _ g.ne] at hd'
    exact hw.diff hd'
  have ht₀ : t = 0 := (mul_eq_zero.mp (sub_eq_zero.mp he).symm).resolve_right g.toThree.seed
  exact (div_eq_zero_iff.mp ht₀).resolve_right g.ne

end Twin

end J2.ThreeEightyNine.Eights
