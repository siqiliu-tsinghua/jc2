module

public import J2.TwoFiftyTwo.Seventeen.Input
public import J2.Path.SideSeries

/-! # Third-order poles above the seventeenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k b D d u c M g : ℕ}

/-- The first nonzero residue at the crossing has index six. With a
gap d to the parent side, its index there is d·(m+1)+6. -/
theorem detect (h : Face 2 3 6 2 m P Q f J)
    (t : Seventeen.Marked m (center z P) (center z Q) (f.comp (X+C z)) J)
    (hd : 0 < d) (hn : d*(2*m)+(d*(3*m)+100) ≤ 400)
    (hp : Bound (inward d ↑(1:ℕ)) U (-((d:ℤ)*↑(2*m:ℕ))))
    (hq : Bound (inward d ↑(1:ℕ)) V (-((d:ℤ)*↑(3*m:ℕ))))
    (hu : reindex (inward d ↑(1:ℕ)) (-((d:ℤ)*↑(2*m:ℕ))) 1 U = P)
    (hv : reindex (inward d ↑(1:ℕ)) (-((d:ℤ)*↑(3*m:ℕ))) 1 V = Q)
    (hi : i ≤ d*(m+1)+6) (hh : Value U V (2*m) 400 i w) :
    w = 0 ↔ i < d*(m+1)+6 := by
  have hm := t.multiple
  have he : d*(2*m-1)+d*(m+1) = d*(3*m) := by
    rw [← mul_add,show 2*m-1+(m+1) = 3*m by omega]
  by_cases hlt : i < d*(m+1)
  · exact iff_of_true (hh.early (by omega) hd (by decide : 0 < 1)
      hp hq (by omega) (by omega)) (by omega)
  have hs := hh.next (by omega) hd (by decide : 0 < 1)
    hp hq (j := i-d*(m+1)) (M := 100) (by omega) (by omega)
  rw [hu,hv] at hs
  obtain ⟨T,R,hr,rfl⟩ := hs
  have ht := hr.border_of_degree (by decide) (h.monic.pow 2)
    (by rw [natDegree_pow,h.degree]) (one_ne_zero (α := K)) (by simpa using h.first)
  rw [← shift_entry hr.low (by omega) z,
    t.initial (hr.shift z) (by rw [border_center,border_center,ht,h.first]) (by omega)]
  omega

theorem propagate (h : Branch P Q H z g 2 3 M m 3 1 6 2 17)
    (s : PositiveSide P Q L 2 3 g n b M m u 1 l D c)
    (hm : 18 < m) (hb : m < b) (hc : TwoFiftyTwo.seventeenCorners M m)
    (hd : 0 < d) (hu : u = 3+d) (he : D = 6+d*m)
    (hl : c*l ≤ D) (hw : d*l < D) (hn : d*(2*m)+(d*(3*m)+100) ≤ 400)
    (ht : D+d+2*(2*D) < 400)
    (hp : Top (axis 1) P (↑(2*b:ℕ))) (hr : Fraction P Q (2*b) A R)
    (hn' : A*slice P (2*b) ≠ 0) :
    slice R (2*b-1) ≠ 0 ∧
      (A*slice P (2*b)).rootMultiplicity 0 ≤ (slice R (2*b-1)).rootMultiplicity 0+3 := by
  obtain ⟨a,e,J,ha,he',hf⟩ := Cover.face_coordinates h
  have ht' := TwoFiftyTwo.seventeen_mark h hm hc hf
  obtain ⟨T,W,hw',h0,_,hsrc,hx⟩ :=
    s.expansion hp hr ha he' (e := D+u) (by omega) (N := 400) (by decide)
  have hU := s.first.bound
  have hV := s.second.bound
  rw [Nat.cast_one] at hU hV
  obtain ⟨h₁,h₂⟩ := hU.parent_gap a (m := 2*m) (d := d) h.leading_left.bound
    (by rw [he]; ring) (by omega)
  obtain ⟨h₃,h₄⟩ := hV.parent_gap e (m := 3*m) (d := d) h.leading_right.bound
    (by rw [he]; ring) (by omega)
  have hk : D+d = d*(m+1)+6 := by rw [he]; ring
  have hz (i : ℕ) (hi : i ≤ D+d) : (slice W (2*b-1)).coeff i = 0 ↔ i < D+d := by
    rw [slice_coeff,hk]
    apply detect hf ht' hd hn h₁ h₃ h₂ h₄ (by omega)
    refine s.select ha he' rfl rfl hw' h0 hsrc (by omega) hb hi ht ?_ (SideVanish.light hl)
    have hv := mul_le_mul_of_nonneg_right
      (show (↑(2*D:ℕ):ℤ)+i-↑(3*D:ℕ) ≤ d by omega) (Int.natCast_nonneg (2*l))
    apply hv.trans_lt
    exact_mod_cast (show d*(2*l) < 2*D by rw [mul_left_comm]; omega)
  have h₅ : X^(D+d) ∣ slice W (2*b-1) :=
    X_pow_dvd_iff.mpr fun i hi => (hz i hi.le).mpr hi
  have h₆ := mt (hz (D+d) le_rfl).mp (lt_irrefl _)
  obtain ⟨hs,hx⟩ := hx.ramified_order (by decide) hn' (by omega : D+d < 400) h₅ h₆
  exact ⟨hs,by norm_num at hx; omega⟩

theorem link (h : Branch P Q H z 96 2 3 57 21 3 1 6 2 17)
    (s : PositiveSide P Q L 2 3 96 72 24 57 21 5 1 3 48 4)
    (hp : Top (axis 1) P 48) (hr : Fraction P Q 48 A R) (hn : A*slice P 48 ≠ 0) :
    slice R 47 ≠ 0 ∧ (A*slice P 48).rootMultiplicity 0 ≤ (slice R 47).rootMultiplicity 0+3 := by
  have hs := propagate (d := 2) h s (by decide) (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hp hr hn
  exact hs

end J2.SeventeenLink
