module

public import J2.ThreeNinetyOne.Eleven.Rows
public import J2.ThreeNinetyOne.Eleven.Probe
public import J2.Residue.NextAmplitude

/-! # Reading the two moments on the terminal edge -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Poles TwoTwentyEight
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J β u v w c : K} {H A B a b f g s : K[X]} {i j k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Signal.front (h : Signal P Q β) (t : Site P Q f g s β J) :
    Amplitude (line 44 0 P) (line 55 0 Q) 0 := by
  have ht : AtIndex (expandAt 44 P) (expandAt 55 Q) 44 2 0 0 :=
    h.first.zoom_to (by decide) (by decide : 0 < 1) (by decide : 0 < 2)
      t.p (zoom_eq t.q) (by decide) (by decide)
  have hd : (border (expandAt 44 P)).natDegree = 44 := t.term.da
  obtain ⟨T,hT,hc,hv⟩ := ht.read_zero (by decide) (by decide) hd
  simp only [line,coeffX_zero]
  refine ⟨T,?_,?_,hv⟩
  · rw [hd]
    by_cases hn : T = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr hT
  simpa [hd] using hc

def mark (A B a b : K[X]) (β v : K) :=
  A*(C (β/6)*X*b+(X^2+C v)*B)-a*(C (β/6)*X*B)

omit [IsAlgClosed K] in
theorem Signal.next (h : Signal P Q β) (t : Site P Q f g s β J) :
    ∃ v, Amplitude (line 44 0 P^2)
      (mark (line 44 0 P) (line 55 0 Q) (line 44 1 P) (line 55 1 Q) β v) 0 := by
  obtain ⟨a,b,c,d,e,l,hm,hv⟩ := h.second
  obtain ⟨W,hw,h₀,h₁⟩ := probe (a:=a) (b:=b) (d:=d) (e:=e) hm
  have hq : zoom 1 2 ((test a b c d e l-MvPolynomial.C (c*l))*Q) =
      x K^56*(W*expandAt 55 Q) := by
    rw [map_mul,hw,zoom_eq t.q,expandAt]
    ring
  have ht : AtIndex (expandAt 44 P) (W*expandAt 55 Q) 44 2 1 0 :=
    hv.zoom_to (by decide) (by decide : 0 < 1) (by decide : 0 < 2)
      t.p hq (by decide) (by decide)
  have hd : (border (expandAt 44 P)).natDegree = 44 := t.term.da
  have hx := ht.amplitude (by decide) (by decide) hd (.inl rfl) (by omega)
  rw [coeffX_first_mul,map_mul,h₀,h₁] at hx
  exact ⟨l*b+c*e,by simpa only [line,coeffX_zero,mark] using hx⟩

end J2.ThreeNinetyOne.Eleven
