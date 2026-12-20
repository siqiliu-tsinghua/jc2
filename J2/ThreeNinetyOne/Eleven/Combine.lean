module

public import J2.ThreeNinetyOne.Eleven.Read
import J2.ThreeEightyFour.HalfParts
import J2.Fourteen23.Translation

/-! # Separating the sixth and the seventh coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Poles TwoTwentyEight
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J β u v w c : K} {H A B a b f g s : K[X]} {i j k : ℕ}

omit [IsAlgClosed K] in
theorem Drift.separate (m : Drift A B a b u w c)
    (ha : 2 ≤ A.natDegree) (hl : Amplitude A B 0)
    (hm : Amplitude (A^2) (mark A B a b β v) 0) (hw : 43*β*w = 4) :
    Amplitude A (X^2*B) 0 := by
  obtain ⟨t,hr⟩ := Fourteen23.amp (by omega : 0 < A.natDegree) (X^2*B)
  have hi := ThreeEightyFour.Half.even_shift (j:=1) (v:=0) ha
    (.inr (by simpa using hl)) hr u w
  have hs := ((hr.extend.scale (4-β/6*w)).add (hl.extend.scale (4*v))).add
    (hi.scale (4*(β/6)))
  have hh := hm.scale 4
  have ht := hh.unique (hs.congr (by
    refine ⟨-C (β/6)*C c*X,?_⟩
    simp only [mark,map_mul,map_ofNat,map_sub,pow_one]
    linear_combination C (β/6)*X*A*m.q - 4*C (β/6)*X*B*m.p))
  norm_num at ht
  have hz : t = 0 := by
    linear_combination - (129/490)*ht + (13/980)*t*hw
  exact hz ▸ hr

omit [IsAlgClosed K] in
theorem Site.vanish (t : Site P Q f g s β J)
    (h : Amplitude (line 44 0 P) (X^j*line 55 0 Q) 0)
    (hi : i ≤ 7) (he : 2*i = j+12) : s.coeff i = 0 := by
  have hd : (border (expandAt 44 P)).natDegree = 44 := t.term.da
  simp only [line,coeffX_zero] at h
  obtain ⟨T,ht,hc,hdv⟩ := h
  rw [zero_mul,hd] at hc
  rw [hd] at ht
  exact t.term.missing (p := 1) (j := 1) (w := j) (d := i) (e := 1) (R := T)
    (by decide) (by omega) (by omega) rfl (by omega)
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht))
    hc (by simpa only [pow_one] using hdv) (t.jet.lower (by omega))

theorem Input.no_signal (h : Input P Q R β J) (z : Signal P Q β) : False := by
  obtain ⟨f,g,s,t⟩ := h.site
  obtain ⟨u,w,c,m⟩ := t.moves
  have hl := z.front t
  obtain ⟨v,hv⟩ := z.next t
  have hr := m.separate (by rw [t.degree]; decide) hl hv (h.quadratic t m)
  rcases nonzero t.term t.jet with h₆|h₇
  · exact h₆ (t.vanish (j:=0) (by simpa using hl) (by decide) rfl)
  exact h₇ (t.vanish hr (by decide) rfl)

open TwoTen.Ten in
theorem Input.late (h : Input P Q R β J) :
    ∃ U V W δ, Input U V W β J ∧ Box U 24 4 δ ∧ Box V 30 5 δ := by
  obtain ⟨U,V,W,h',⟨δ,h₁,h₂⟩|⟨hp,a,ho⟩⟩ := h.split
  · exact ⟨U,V,W,δ,h',h₁,h₂⟩
  exact (h'.no_signal (h'.signal hp ho)).elim

end J2.ThreeNinetyOne.Eleven
