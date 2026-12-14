module

public import J2.TwoTwentyFour.Quadratic
public import J2.TwoThirtyOne.Single
public import J2.Residue.AtFace
public import J2.Residue.Select

/-! # First residue indices at the terminal widths 5/7 and 4/7 -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
    {f : Polynomial K} {J z : K} {r k B i j n M : ℕ} {A : Polynomial K}

/-- The ordinary local residue has its first nonzero term at index j. -/
def Initial (K : Type*) [Field K] (r k j : ℕ) : Prop :=
  ∀ {U V : Plane K} {F : Polynomial K} {L t w : K} {b i : ℕ},
    Face r 7 3 2 b U V F L → F.rootMultiplicity t = k →
      i ≤ j → Value (center t U) (center t V) (r*k) 200 i w → (w = 0 ↔ i < j)

theorem initial_five : Initial K 3 5 12 := by
  intro U V F L t w b i h hz hi hv
  have hc := h.chart hz (by decide)
  rcases hi.eq_or_lt with rfl|hi
  · obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero t
    rw [hz] at hG
    obtain ⟨A,B,T,form,hd,he,hdiv⟩ := hc.contribution
      h.first h.second (h.centered t) (a := 4) (b := 7) (d := 1)
      (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hG hv
    obtain ⟨_,_,ht⟩ := form.compress (by norm_num [h.jn]) (by decide) (by decide)
      (by decide) (q := 7) rfl
    exact iff_of_false (fun hw => TwoTwentyFour.plain_five ht hd
      (he.trans (by rw [hw,zero_mul])) hdiv) (by decide)
  obtain ⟨_,_,path,_,s⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 4 7) rfl
  exact iff_of_true ((hv.shifts (by decide) path).early (by decide) s.ap s.bp s.first s.second
    (by omega) (by decide)) hi

theorem initial_four : Initial K 2 4 15 := by
  intro U V F L t w b i h hz hi hv
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,path,h',s⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) rfl
  rcases hi.eq_or_lt with rfl|hi
  · obtain ⟨_,hn,hj⟩ := h'.equation
    have ha := h'.first.column_degree s.ap s.bp s.first
    have hb := h'.second.column_degree s.ap s.bp s.second
    have he := s.end_eqn hj (d := 1) rfl (by decide) rfl
    obtain ⟨R,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
      s.ap s.bp s.first s.second rfl (by decide) ha
    apply iff_of_false _ (by decide)
    intro hw
    exact GD.linear_residue (A := initialCol U 5 7 8) (B := initialCol V 5 7 28)
      (q := 5) (d := 3) (w := 0) (p := 1) (j := 1) (e := 5)
      ha hb (fun _ => s.first.initial_gap s.coprime) (fun _ => s.second.initial_gap s.coprime)
      he (by norm_num [hn]) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl hd
      (by simpa using hdiv) (hr.trans (by rw [hw,zero_mul]))
  exact iff_of_true ((hv.shifts (by decide) path).early (by decide) s.ap s.bp s.first s.second
    (by omega) (by decide)) hi

theorem Initial.column {T W : Plane K} (h : Initial K r k j)
    (g : Face r 7 3 2 B P Q f J) (hz : f.rootMultiplicity z = k)
    (hk : 0 < k) (hm : k < B) (hl : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 1)
    (hj : r*3+j = 21) (hw : Piece P Q T W (r*B) 200) (ht : border T = border P)
    (hi : i ≤ j) : entry W i (r*B-1) = 0 ↔ i < j := by
  have hr : 0 < r := by have := g.left; omega
  have ho (t : K) : (border T).rootMultiplicity t = r*f.rootMultiplicity t := by
    rw [ht,g.first,order_pow g.monic.ne_zero]
  refine h g hz hi (hw.select (by rw [ho,hz]) (Nat.mul_pos hr hk)
    (Nat.mul_lt_mul_of_pos_left hm hr) (by omega) g.source ?_)
  intro t hn _
  have hx := Nat.mul_le_mul_left r (hl t hn)
  rw [ho]
  refine ⟨by push_cast; omega,?_⟩
  have hneg := mul_nonpos_of_nonpos_of_nonneg (by omega : (↑(r*3:ℕ):ℤ)+i-↑(7*3:ℕ) ≤ 0)
    (Int.natCast_nonneg (r*f.rootMultiplicity t))
  omega

/-- With one marked orbital root, the horizontal residue has pole order at most three. -/
theorem Initial.direct (h : Initial K r k j)
    (g : Branch P Q H z n r 7 M B 3 1 3 2 k)
    (hz : (GD.unitLeading (col H)).rootMultiplicity (z^3) = k)
    (hk : 0 < k) (hm : k < B)
    (hl : ∀ t : K, t ≠ z^3 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1)
    (hj : r*3+j = 21)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hr : Fraction P Q (r*B) A R)
    (hd : A*slice P (r*B) ≠ 0) :
    slice R (r*B-1) ≠ 0 ∧ (A*slice P (r*B)).rootMultiplicity 0 ≤
      (slice R (r*B-1)).rootMultiplicity 0+3 := by
  have hn := Nat.mul_pos g.degrees.left_pos (hk.trans hm)
  obtain ⟨U,V,T,W,J,hf,hw,ht,hx⟩ :=
    g.face_piece hp hn (e := j+3) (by omega) (N := 200) (by decide) hr
  have h₁ : X^j ∣ slice W (r*B-1) := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact (h.column hf hz hk hm hl hj hw ht hi.le).mpr hi
  have h₂ : (slice W (r*B-1)).coeff j ≠ 0 := by
    rw [slice_coeff]
    exact mt (h.column hf hz hk hm hl hj hw ht le_rfl).mp (lt_irrefl _)
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by omega : j < 200) h₁ h₂
  exact ⟨h₃,by omega⟩

end J2.TwoFiftyTwo
