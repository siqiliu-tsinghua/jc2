module

public import J2.MomentLimit.Arc
public import J2.Moment.BoxQuotient

/-! # Clearing a quotient at a common translated depth -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue Moment Light

variable {K : Type*} [Field K] {P Q B R : Plane K} {m M n N d e i j t l r : ℕ}
    {p : Polynomial K}

theorem move_piece (h : Piece P Q B R m N) (p : Polynomial K) :
    Piece (translateY p P) (translateY p Q) (translateY p B) (translateY p R) m N := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  refine ⟨⟨h.monic.bound.translateY p,(h.monic.bound.translateY_top _).trans h.monic.top⟩,
    h.low.subst (bound_x _ _) ((bound_y _ _).add ((along_bound _).mono (by decide))),
    translateY p V,translateY p H,translateY p Z,translateY p T,?_,?_,?_⟩
  · rw [translateY,border_subst,border_subst]
    exact hc.map (Polynomial.compRingHom _)
  · simp [hp,translateY]
  · simp [hq,translateY]

theorem clear (h : Bound (axis 1) P m) (hs : (slice P m).eval 0 = 1)
    (hm : 0 < m) (hd : 0 < d) (hp : Deep d (d*m) (translateY p P))
    (hq : Deep d r (translateY p Q)) (ht : l+d*(m-1) < r)
    (hb : Bound (axis 1) Q n) (he : m+e = n) :
    ∃ Z, Box Z l e ∧ x K^(l+1) ∣ Q-P*Z := by
  have hp' : Bound (inward d (↑(1:ℕ))) (translateY p P) (-((d:ℤ)*m)) := by
    rw [Nat.cast_one,← Nat.cast_mul]; exact hp
  have hf := pure_border (h.translateY p) (by rw [h.translateY_top,hs]) hd
    (by simpa using hp')
  obtain ⟨B,u,H⟩ := model h hs (d*m+r+l+1)
  have hv : Quiet B (along u*Q) m (l+1) := by
    intro L T hr i hi
    rw [mul_left_comm L] at hr ⊢
    have a := H.piece hr
    have hB : border (translateY p B) = X^m := by
      rw [← hf,translateY,border_subst,border_subst,H.border_eq (by omega)]
    have g := (move_piece a p).zoom hm hB hd (by decide : 0 < 1) hp'
      (by omega : d*m+r ≤ 1*(d*m+r+l+1))
    have hQ : Bound (inward d (↑(1:ℕ))) (translateY p Q) (-(r:ℤ)) := by
      rw [Nat.cast_one]; exact hq
    have hv : x K^r ∣ zoom d 1 (translateY p (L*Q)) := by
      rw [map_mul,map_mul,zoom_eq hQ]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hl : 1*i+d*(m-1) < r := by omega
    have hu := g.cancel hl ((pow_dvd_pow _ hl).trans hv)
    have hb' : Bound (axis 1) (along u*(L*Q)-B*T) (↑(m-1:ℕ)) := hr.mono (by omega)
    rw [entry_zoom d (by decide),← slice_coeff,hb'.translateY_top,slice_coeff] at hu
    exact hu
  obtain ⟨Z,hy,hx,hz⟩ := H.clear hm (by omega) hb hv
  exact ⟨Z,⟨hx.mono (by omega),hy.mono (by omega)⟩,hz⟩

/-- A test whose reversed numerator is deep enough has zero residue
above the difference in the two horizontal degrees. -/
theorem cutoff (h : Box P m M) (g : Box Q n N) (hs : (slice P M).eval 0 = 1)
    (hm : 0 < m) (hd : 0 < d) (hM : M = d*m)
    (hp : Deep d M (translateY p (Moment.turn m M P)))
    (hq : Deep d r (translateY p (Moment.turn n N Q)))
    (he : m+e = n) (hl : M+l = j+1+N) (ht : l+d*(m-1) < r)
    (hi : e < i) (hi' : i < t) :
    ∃ B R, Piece P (y K^j*Q) B R M t ∧ border B = border P ∧ entry R i (M-1) = 0 := by
  have hpos : 0 < M := hM ▸ Nat.mul_pos hd hm
  obtain ⟨Z,hZ,hz⟩ := clear (turn_bound m M P).right (h.turn_top hs) hm hd
    (by rw [← hM]; exact hp) hq ht (turn_bound n N Q).right he
  have ha := h.mark g hZ hl he hpos hz
  obtain ⟨B,R,hR,hB,hc⟩ := (ha.poly_unit hs).jet hpos (show 0 < t by omega)
  have hh : (slice (Moment.turn l e Z) 0).natDegree ≤ e :=
    (turn_bound l e Z).left.slice_degree (by simp)
  exact ⟨B,R,hR,hB,(hc i hi').trans (coeff_eq_zero_of_natDegree_lt (hh.trans_lt hi))⟩

end J2.MomentLimit
