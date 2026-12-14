module

public import J2.TwoFifty.Fifth.Exterior
public import J2.Poles.ReverseFace
public import J2.NinetyNine.EightSupport

/-! # Width two at either root of the reverse column -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q U : Plane K}
    {J z t : K} {a b : ℕ}

theorem Pair.full (h : Pair P Q z J) (hq : Level (dir 1 2) Q 50)
    (he : invert 2 50 Q = U) (hs : Starts U 25) (ha : 0 < a)
    (hb : 0 < b) (hlt : a*25 < b*50) (hw : Bound (inward a b) U (-((a:ℤ)*25))) :
    ∃ d, (col (front U 25 a b)).rootMultiplicity d = 25 := by
  subst U
  have ht := hs.top hw
  have hd := hs.front_degree ha hb
  have hn : col (front (invert 2 50 Q) 25 a b) ≠ 0 := ht.faceCol_ne (by simp [hb.ne'])
  obtain ⟨d,hd'⟩ := IsAlgClosed.exists_root _ (by
    rw [degree_eq_natDegree hn,hd]; decide)
  obtain ⟨hf,hc⟩ := hq.reverse_face ht (by omega)
  have ho := h.order (by simp; omega) (by simp [hb.ne']) (by simp; omega) hf d
  rw [hc] at ho
  exact ⟨d,le_antisymm ((order_le_degree _ d).trans_eq hd)
    (Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr hd') ho)⟩

/-- Each block remains a single root through all inward slopes below two.
Translations of degree one lift to translations of degree one before inversion. -/
theorem Pair.width (h : Pair P Q z J) (hq : Level (dir 1 2) Q 50)
    (hs : Starts (center t (invert 2 50 Q)) 25) :
    ∃ d, Bound (inward 2 1) (subst (x K) (shiftY 1 d) (center t (invert 2 50 Q))) (-50) := by
  let V := center t (invert 2 50 Q)
  have step : ∀ {A B R : Plane K}, Pair A B z J → Level (dir 1 2) B 50 →
      invert 2 50 B = R → Starts R 25 →
      Bound (inward 2 1) R (-50) ∨
        Wide (front R 25 1 1) ∧ ∃ d, ∀ a b : ℕ, 0 < a → 0 < b →
          Wide (front (subst (x K) (shiftY 1 d) R) 25 a b) → b < a := by
    intro A B R g hB he hr
    obtain ⟨a,b,ha,hb,hl,hw,ht⟩ := slope hr (by decide) (by decide : 0 < 50)
    rcases lt_or_ge (a*25) (b*50) with hlt|hle
    · obtain ⟨hc,hf⟩ := ht hlt
      have hh : Split R R (front R 25 a b) 1 1 25 a b :=
        ⟨hf.ne,homogeneous_face _ _ _,hf,hr.front_height ha b,1,1,one_ne_zero,one_ne_zero,by simp⟩
      obtain ⟨d,hd⟩ := g.full hB he hr ha hb hlt hw
      obtain rfl := hh.integer hb hc (by decide) hd
      have : a = 1 := by omega
      subst a
      refine Or.inr ⟨hf,d,?_⟩
      intro i j hi hj hv
      obtain ⟨ht',hh'⟩ := shiftY_front hw d
      simpa using hv.after hi hj ht' (hh'.symm ▸ hh.translate hd)
    exact Or.inl (weaken (u := 2) (v := 1) hw hb (by omega))
  have g := h.shift (by decide : 0 < 2) t
  have hv := hq.subst (bound_x K _) (bound_shiftY (n := 2) (by decide) t)
  have he : invert 2 50 (subst (x K) (shiftY 2 t) Q) = V := reindex_shear (by decide) _ _ _
  rcases step g hv he hs with hk|⟨_,d,hd⟩
  · exact ⟨0,by simpa [V,shiftY] using hk⟩
  have he' := hv.reverse_shift (m := 1) (n := 1) (by decide) d
  change invert 2 50 _ = subst _ _ (invert 2 50 _) at he'
  rw [he] at he'
  have hr := hs.shift (show border (shiftY 1 d) = X by simp [shiftY])
  have hg := g.shift (by decide : 0 < 1) d
  have hw := hv.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) d)
  rcases step hg hw he' hr with hk|⟨hf,_⟩
  · exact ⟨d,hk⟩
  exact (lt_irrefl 1 (hd 1 1 (by decide) (by decide) hf)).elim

end J2.TwoFifty.Fifth
