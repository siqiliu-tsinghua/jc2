module

public import J2.Seven345.Opposite
import J2.Seven345.Variation
import J2.Seven345.Clock
import J2.Poles.PrincipalBound
import J2.Poles.ResidueCap

/-! # Two sevenfold roots and four simple roots in degree 345

First rule out cancellation of the sixth residue. This gives the two
horizontal degree bounds. In the new coordinates, comparison of the two
eighth entries identifies the angles and gives the two endpoint conditions
on the same quartic.
-/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Residue Poles SevenPair TwoTwentyEight Check

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R A B : Plane K} {f M : K[X]} {J : K}

private theorem compare (h : Input P Q R f J) (d : PairFactor f M 7 4)
    (g : Clearance 18 P Q A B)
    (alt : entry R 6 53 = 0 ∨ Regular P Q f J) : False := by
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  obtain ⟨v,σ,s⟩ := g.site h.ends d e₀
  obtain ⟨w,τ,t⟩ := g.site h.ends d e₁
  have ha := s.head
  have hb := t.head
  have hv := s.nz
  have hw := t.nz
  have hx := Angle.root s.leading
  have hy := Angle.root t.leading
  have hr : ratio M ≠ 0 := div_ne_zero d.right d.left
  have hr' : 1*M.eval 1 = -ratio M*(-1*M.eval 0) := by
    have := d.left
    unfold ratio
    field_simp
  have hs := same_source ha hr hw hr' s.source_eq t.source_eq
  have hn : 1*M.eval 1/w^4 = -ratio M*((v/w)^2)^2*(-1*M.eval 0/v^4) := by
    rw [hr']
    field_simp
  have ho := h.opposite g
  rw [s.amp_eq,t.amp_eq] at ho
  have hl := div_ne_zero ha (pow_ne_zero 4 hv)
  have hm := div_ne_zero hb (pow_ne_zero 4 hw)
  have ham := amplitudes hl hn ho
  rcases alt with hz|reg
  · have he := g.pole h.ends h.table.poly
    have h₀ := (g.local_bounds h.ends e₀).2
    have h₁ := (g.local_bounds h.ends e₁).2
    rw [slice_coeff,hz,← at_first (k := 40) (i := 6) (j := 4) h₁ 1 (by decide),
      ← at_first (k := 40) (i := 6) (j := 4) h₀ (-1) (by decide),
      s.six_eq,t.six_eq,total_pole hv hw hr'] at he
    exact no_pole hx hy hs ham ((mul_eq_zero.mp he.symm).resolve_left
      (div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hv)))
  have hu : entry (atPoint 0 (-1) A) 4 3 ≠ 0 := by
    rw [s.amp_eq]
    exact mul_ne_zero hl (amp_ne hx)
  obtain ⟨_,h₀,h₁,he⟩ := reg.entries g hu
  rw [eighth s,eighth t] at he
  have eq := same_angle hx hy hl hm ho he
  obtain ⟨c,hc⟩ := h.ends.common
  have hd := relative ha hw hr' (shared s d h.ends e₀ hc) (shared t d h.ends e₁ hc)
  have q₀ := second s d h.ends e₀
  have q₁ := second t d h.ends e₁
  rw [h₀,s.amp_eq] at q₀
  rw [h₁,t.amp_eq] at q₁
  rw [← eq] at hs ham hd q₁
  have hsource : Angle.source (value σ 83) ≠ 0 := by
    rw [s.source_eq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ha)))
      (pow_ne_zero _ hv)) h.jn
  obtain ⟨hp,hq⟩ := scales hs hsource ham (amp_ne hx)
  exact clock h.toFace d h.simple hp hq (corrections hx
    (by rw [hq,← pow_add]; exact hp) hd q₀ q₁ hl hm)

theorem Input.eliminate (h : Input P Q R f J) : False := by
  obtain ⟨M,d⟩ := pair_factor h.toFace h.leftRoot h.rightRoot (d := 4) rfl
  have hn : entry R 6 53 ≠ 0 := by
    obtain ⟨A,B,g⟩ := h.ends.clear
    exact fun he => compare h d g (.inl he)
  obtain ⟨U,V,W,g,hU,hV⟩ := h.toData.bounds_of_residue (by decide) (by decide) (by decide)
    (p := 5) (by decide) rfl (z := 0) (by rw [h.leftRoot]; decide) (by rw [h.leftRoot]; decide) hn
  have k : Input U V W f J := ⟨g,h.leftRoot,h.rightRoot,h.simple⟩
  obtain ⟨A,B,s⟩ := k.ends.clear
  exact compare k d s (.inr ⟨k.ends,hU,hV⟩)

end J2.Seven345
