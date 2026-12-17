module

public import J2.Fourteen345.Angular
public import J2.Fourteen345.Recurrence
public import J2.Poles.ResidueCap
public import J2.Poles.PrincipalBound
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Moment.BoxQuotient

/-! # The crossing with four light roots and a fourteenfold pole in degree 345 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Residue Poles Minors MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H B S : Plane K} {F : K[X]} {J z : K} {i j : ℕ}

structure Input (P Q R : Plane K) (F : K[X]) (J : K) : Prop extends
    Data 4 5 3 2 18 4 P Q R F J where
  root : F.rootMultiplicity 0 = 14
  light : ∀ t : K, t ≠ 0 → F.rootMultiplicity t ≤ 1

namespace Input
variable (h : Input P Q R F J)
include h

theorem value (hr : Piece P (y K^j*Q) B S 72 128) (hb : border B = border P) (hi : i ≤ 5) :
    Value P (y K^j*Q) 56 128 i (entry S i 71) := by
  have hz : (border B).rootMultiplicity 0 = 56 := by
    rw [hb,h.first,order_pow h.monic.ne_zero,h.root]
  have hv := hr.select_power hz (by decide) (by decide) (i := i)
    (by omega : i+2*12 < 128) (h.toData.source.multiple _) (by
      intro t ht _
      rw [hb,h.first,order_pow h.monic.ne_zero]
      have := h.light t ht
      have hu : (↑(4*3:ℕ)+i-↑(5*3:ℕ):ℤ) ≤ 2 := by omega
      exact ⟨by omega,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg _))
        (by omega)⟩)
  simpa [center] using hv

theorem three : entry R 3 71 ≠ 0 := by
  obtain ⟨f,g,u,w,c,s⟩ := site h.toData.toFace h.root
  have hv := h.value (j := 0) (by simpa only [pow_zero,one_mul] using h.table.forward 128)
    (B := P) (S := R) rfl (by decide : 3 ≤ 5)
  exact s.nonzero (Or.inl rfl) rfl (s.leading rfl (by decide) hv)

theorem boxed (hp : Bound (axis 0) P 12) (hq : Bound (axis 0) Q 15) : False := by
  obtain ⟨f,g,u,w,c,s⟩ := site h.toData.toFace h.root
  have ht : Residue.Table P Q R 72 90 4 := h.table
  choose T hT using moment_table ht (by decide) (by decide)
  let M := forward T 72
  have hv (j i : ℕ) (hi : i ≤ 5) : Value P (y K^j*Q) 56 128 i ((M j).coeff i) := by
    rw [show M j = slice (T j) (72-1) from rfl,slice_coeff]
    exact h.value ((hT j).forward _) rfl hi
  have h₄ : Value P (y K^4*Q) 56 128 4 0 := by
    have hx : Moment.Box P 12 72 := ⟨hp,ht.monic.bound⟩
    have hy : Moment.Box Q 15 90 := ⟨hq,ht.second.axis_of_level (by decide)⟩
    obtain ⟨B,S,hr,hb,he⟩ := hx.cutoff hy ht.poly.origin (by decide) (d := 3) rfl
      (j := 4) (by decide) (by decide) h.equation (k := 1) (by decide)
      (i := 4) (t := 128) (by decide) (by decide)
    exact he ▸ h.value hr hb (by decide : 4 ≤ 5)
  have h₅ := s.next_zero (by decide) (by decide) h₄ (s.leading rfl (by decide) (hv 5 4 (by decide)))
  have hw : Signals M := by
    refine ⟨s.nonzero (Or.inl rfl) rfl (s.leading rfl (by decide) (hv 0 3 (by decide))),
      ?_,h₅,?_⟩
    · intro i j hj hi
      have hh := hv j i (by omega)
      rw [← pow_one Q] at hh
      exact hh.early (by decide) s.tie.ap s.tie.bp s.tie.first (s.tie.second.ypow_mul j 1)
        (by omega) (by omega)
    intro he
    have hg := hv 9 5 (by decide)
    rw [he] at hg
    obtain ⟨a,ha⟩ := Fourteen23.amp (A := border (Cluster.focus 1 5 56 P))
      (by rw [s.form.da]; decide) (X^(9+1)*border (Cluster.focus 1 5 70 Q))
    exact s.nonzero (Or.inr rfl) rfl ha (s.next_zero (by decide) (by decide) hg ha)
  exact hw.impossible (bound h.toData hT)

theorem eliminate : False := by
  obtain ⟨U,V,W,g,hp,hq⟩ := h.toData.bounds_of_residue (by decide) (by decide)
    (by decide) (p := 5) (by decide) rfl (z := 0)
    (by rw [h.root]; decide) (by rw [h.root]; decide) h.three
  exact Input.boxed ⟨g,h.root,h.light⟩ hp hq

end Input

theorem exclude (g : Routed P Q H z 4 5 51 18 51 18 3 1 3 2 14 ⟨51,3,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,W,a,h,_,_⟩ := Cover.full g.toBranch (γ := 4) rfl rfl
  let F := GD.unitLeading (col H)
  have ho (t : K) : (F.comp (X+C (z^3))).rootMultiplicity t = F.rootMultiplicity (t+z^3) := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  apply Input.eliminate ⟨h.translate (z^3),?_,?_⟩
  · rw [ho,zero_add,hz]
  intro t ht
  rw [ho]
  exact hl _ (by simpa using ht)

end J2.Fourteen345
