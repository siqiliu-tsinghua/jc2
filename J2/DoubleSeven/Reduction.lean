module

public import J2.DoubleSeven.Classify

/-! # Reducing the determinant and the two angular invariants -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular Good IsLocalRing

variable {K : Type*} [Field K] {B : ValuationSubring K} {i j : Fin 5}
    {p ν p' ν' h r s u v k x y w₀ w₁ A t e l q n : K}
    {r' s' u' v' h' k' : ResidueField B}

def specializes (B : ValuationSubring K) (p : Frame K) (q : Frame (ResidueField B)) : Prop :=
  ∃ m : Frame B, m.map B.subtype = p ∧ m.map (residue B) = q

theorem frame_red {a b c : K} {a' b' c' : ResidueField B}
    (hr : Red B r r') (hs : Red B s s') (hu : Red B u u') (hv : Red B v v')
    (hh : Red B h h') (hk : Red B k k') (ha : Red B a a') (hb : Red B b b') (hc : Red B c c') :
    specializes B (Frame.mk r s u v h k a b c) (Frame.mk r' s' u' v' h' k' a' b' c') := by
  obtain ⟨r₀,rfl,rfl⟩ := hr
  obtain ⟨s₀,rfl,rfl⟩ := hs
  obtain ⟨u₀,rfl,rfl⟩ := hu
  obtain ⟨v₀,rfl,rfl⟩ := hv
  obtain ⟨h₀,rfl,rfl⟩ := hh
  obtain ⟨k₀,rfl,rfl⟩ := hk
  obtain ⟨a₀,rfl,rfl⟩ := ha
  obtain ⟨b₀,rfl,rfl⟩ := hb
  obtain ⟨c₀,rfl,rfl⟩ := hc
  let m := Frame.mk r₀ s₀ u₀ v₀ h₀ k₀ a₀ b₀ c₀
  exact ⟨m,rfl,rfl⟩

theorem red_den (h : Red B r r') : Red B (11*r-21) (11*r'-21) := by
  simpa only [Nat.cast_ofNat] using ((Red.nat B 11).mul h).sub (Red.nat B 21)

theorem system_specializes (hr : Red B r r') (hs : Red B s s') (hu : Red B u u') (hv : Red B v v')
    (hh : Red B h h') (hk : Red B k k')
    (hn : h' ≠ 0) (hi : 11*r'-21 ≠ 0) (hj : 11*u'-21 ≠ 0) :
    specializes B (system r s u v h k) (system r' s' u' v' h' k') :=
  frame_red hr hs hu hv hh hk (hh.inv hn) ((red_den hr).inv hi) ((red_den hu).inv hj)

theorem system_red (hr : Red B r r') (hs : Red B s s') (hu : Red B u u') (hv : Red B v v')
    (hh : Red B h h') (hk : Red B k k')
    (hn : h' ≠ 0) (hi : 11*r'-21 ≠ 0) (hj : 11*u'-21 ≠ 0) :
    Red B (system r s u v h k).test (system r' s' u' v' h' k').test :=
by
  obtain ⟨m,h₀,h₁⟩ := system_specializes hr hs hu hv hh hk hn hi hj
  rw [← h₀,← h₁]
  exact ⟨m.test,m.test_map B.subtype,m.test_map (residue B)⟩

structure Chosen (B : ValuationSubring K) (i : Fin 5) (p ν r s : K) : Prop where
  angle : Angle p ν r s
  mark : Red B p (Angular.mark i).z
  first : Red B r (seed i).r
  second : Red B s (seed i).s
  invariant : Red B (ν/p^5) (seed i).m

variable [CharP (ResidueField B) 5189]

theorem choose [CharZero K] (B : ValuationSubring K) [CharP (ResidueField B) 5189]
    (h : Angle p ν r s) : ∃ i, Chosen B i p ν r s := by
  obtain ⟨σ,g,t,rfl,rfl,hr,hs⟩ := h.data
  obtain ⟨i,d⟩ := marks B g t
  obtain ⟨hz,_,_,a,b,c,_⟩ := matched (K := ResidueField B) i
  refine ⟨i,h,d.z,d.l6.solve d.z hz hr a,d.l7.solve d.z hz hs b,?_⟩
  exact (d.p7.mul d.q10).solve (d.z.pow 5) (pow_ne_zero 5 hz)
    (mul_div_cancel₀ _ (pow_ne_zero _ (d.z.ne hz))) c

theorem Chosen.den (_g : Chosen B i p ν r s) : 11*((seed i).r:ResidueField B)-21 ≠ 0 :=
  left_ne_zero_of_mul_eq_one (matched (K := ResidueField B) i).2.2.2.2.2.2.1

theorem Chosen.nonzero (g : Chosen B i p ν r s) : r-1 ≠ 0 :=
  (g.first.sub (.one B)).ne (matched i).2.1

end Extra

end J2.DoubleSeven
