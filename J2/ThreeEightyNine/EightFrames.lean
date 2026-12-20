module

public import J2.ThreeEightyNine.EightSquare
public import J2.Eightfold.Coordinate

/-! # The two normalized clocks forced by four vanishing square moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
open Eightfold

namespace Three

theorem frames_of_affine (g : Three P Q R T f J p n) (h : Mother f F L W c)
    {E : K[X]} (hE : E.natDegree ≤ 1)
    (he : ∀ z ∈ group f 8, (numer T F 1).eval z = E.eval z ∧
      (derivative (numer T F 1)).eval z = (derivative E).eval z) :
    Framed (X^3-1 : K[X]) ∨ ∃ e : K, e^2+e+7 = 0 ∧ Framed (Eightfold.mixed e) := by
  let m := entry (T 2) 3 65
  have hm : m ≠ 0 := g.seed
  let q := 48*J/(13*m^7)
  have hq : ∀ z ∈ group f 8, ∃ e : K, e^2+e+7 = 0 ∧
      q*(E.eval z)^2 = e*(derivative F).eval z := by
    intro z hz
    obtain ⟨_,_,k,hk,_,hs⟩ := g.polar h hz
    refine ⟨4-3*k,by linear_combination 9*hk,?_⟩
    rw [← (he z hz).1]
    change 48*J*_ = 13*_ *m^7*_ at hs
    unfold q; field_simp
    linear_combination hs
  choose! e h₁ h₂ using hq
  obtain ⟨u,v,w,hu,hv,hw,hs,hk⟩ := repeated g.sites e h₁
  have hf : F = (X-C u)*((X-C v)*(X-C w)) := by
    rw [h.roots,hs]
    simp [ClockReduction.sites,hu,hv,hw]
  have hi {z} (hz : F.eval z = 0) : z ∈ group f 8 := by
    simpa [hs] using (show z = u ∨ z = v ∨ z = w by simpa [hf,sub_eq_zero] using hz)
  have ha : u ∈ group f 8 := by simp [hs]
  have hb : v ∈ group f 8 := by simp [hs]
  have hc : w ∈ group f 8 := by simp [hs]
  suffices Framed (X^3-1 : K[X]) ∨ Framed (Eightfold.mixed (e u)) from
    this.imp_right fun hh => ⟨_,h₁ _ ha,hh⟩
  refine coordinate hu hv hw hf hE h.nine h.ten h.eqn h.ne
    (k:=-m^4/4) (by exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hm)) (by norm_num))
    ?_ ?_ (h₁ _ ha) (h₁ _ hc) (h₂ _ ha) (by rw [hk]; exact h₂ _ hb) (h₂ _ hc)
  · intro z hz
    rw [← (he z (hi hz)).1]
    unfold m
    linear_combination (g.polar h (hi hz)).2.1/4
  intro z hz
  rw [← (he z (hi hz)).1,← (he z (hi hz)).2]
  exact (g.derivatives h (hi hz)).1

theorem frames (g : Three P Q R T f J 2 4) (h : Mother f F L W c) (ht : Thin P) :
    Framed (X^3-1 : K[X]) ∨ ∃ e : K, e^2+e+7 = 0 ∧ Framed (Eightfold.mixed e) := by
  obtain ⟨E,hE,he⟩ := g.affine h ht
  exact g.frames_of_affine h hE he

end Three

end J2.ThreeEightyNine.Eights
