module

public import J2.OneFortyFour.Five
public import J2.Residue.Passage
public import J2.Residue.Shifts
public import J2.Local.Terminal
public import J2.Poles.Split

/-! # A finite residue obstruction at a ninefold zero -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

/-- The obstruction at index 13 uses only 75 terms at the ninefold root. -/
theorem nine_value (g : Chart P Q 2 3 12 3 9) (h : Vanishes P Q 18 75 13) : False := by
  obtain ⟨U,V,path,ho⟩ := Stage.resolve_nine g
  have hv := h.shifts (by decide) path
  obtain ⟨J,hn,he⟩ := g.equation
  have hj := path.keep he
  rcases ho with ⟨t,a,α,β,hg⟩|⟨H,t,s,h₅⟩
  · have hw := hv.shift (by decide) (by decide : 0 < 1) t
    obtain ⟨_,_,hp,hz⟩ := hw.through (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
      (by simpa using hg.lowP) (n := 27) hg.lowQ (M := 30) (by decide) (j := 3) rfl
    have ht : localJac 24 36 (subst (x K) (shiftY 1 t) U) (subst (x K) (shiftY 1 t) V) =
        MvPolynomial.C J*x K^57 := by
      norm_num at hj
      rw [localJac_subst_y,hj]; simp [shiftY,y]
    have hq := inward_source hg.lowP hg.lowQ ht
    norm_num at hq
    exact hg.local_nonzero hn hq hp hz
  · have g' : Chart U V 2 3 12 3 9 :=
      ⟨g.left,g.right,g.coprime,g.dp,g.heavy,g.bound,
        ⟨by rw [path.border_eq.1]; exact g.first.ne,by rw [path.border_eq.1]; exact g.first.ord⟩,
        ⟨by rw [path.border_eq.2]; exact g.second.ne,by rw [path.border_eq.2]; exact g.second.ord⟩,
        J,hn,hj⟩
    obtain ⟨_,_,hp,hz⟩ := hv.through (by decide) t.ap t.bp t.first (n := 135)
      (by simpa using t.second) (M := 75) (by decide) (j := 2) rfl
    exact (show Fractional U V H from ⟨t,s,h₅⟩).force g' hp hz

end J2.OneFortyFour
