module

public import J2.Sixteen.Exterior
public import J2.Poles.OuterFacePole
public import J2.Poles.ReverseFace
public import J2.NinetyNine.EightSupport

/-! # The two blocks of the reverse face each stay together to width two -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}
    {W : Weight} {A : ℤ}


private theorem fraction {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (ht : v < 2*u)
    (hd : 20*v ∣ (4*u-v)*10) : ¬u ∣ 2*v := by
  rintro ⟨s,hs⟩
  have hs₁ : 0 < s := pos_of_mul_pos_right (by omega : 0 < u*s) hu.le
  have hs₂ : s < 4 := lt_of_mul_lt_mul_left (by omega) hu.le
  obtain ⟨l,hl⟩ := hd
  have he : 0 < l := pos_of_mul_pos_right (by omega : 0 < 20*v*l) (by omega)
  interval_cases s
  · have : 3 < l := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 20*v by omega)
    have : l < 4 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 20*v by omega)
    omega
  · have : 1 < l := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 20*v by omega)
    have : l < 2 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 20*v by omega)
    omega
  · have : l < 1 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ 20*v by omega)
    omega

theorem Column.single (h : Column P Q R f J b) (ht : Top W P A)
    (hx : 0 < W 0) (hy : 0 < W 1) (hw : W 1 < 2*W 0)
    (he : A = 40*W 0 + 20*W 1) (hd : (faceCol W A P).natDegree = 20) :
    ∃ u, (faceCol W A P).rootMultiplicity u = 20 := by
  have ha : W 0*40 < A := by omega
  have hn := ht.faceCol_ne hx.ne'
  by_contra! hh
  have half (z : K) (hz : 0 < (faceCol W A P).rootMultiplicity z) :
      (faceCol W A P).rootMultiplicity z = 10 := by
    have ht' := (order_le_degree (faceCol W A P) z).trans_eq hd
    have := h.tens hx hy ha ht z
    have := hh z
    omega
  obtain ⟨t,hp,hdiv⟩ := outer_face_pole (E := 40) (F := 60) (c := 4) h.equation
    h.jn rfl hx (by norm_num; omega) ha ht (by omega) (by rwa [hd])
  rw [half t hp] at hdiv
  norm_num at hdiv
  rw [show A-W 0*40 = 20*W 1 by omega,mul_comm (W 0)] at hdiv
  have hg : Gaps 3 (faceCol W A P) := no_half_gap (fraction hx hy hw hdiv)
  have hu := order_le_degree (faceCol W A P) 0
  have := hh 0
  obtain ⟨z,_,hz,hh'⟩ := hg.order_at_zero hn (by omega)
  rw [half z hz,hd] at hh'
  omega

theorem Column.full (h : Column P Q R f J b) (hp : Level (dir 1 2) P 40)
    (he : invert 2 40 P = U) (hs : Starts U 20) (ha : 0 < a)
    (hd : 0 < d) (hlt : a*20 < d*40) (hw : Bound (inward a d) U (-((a:ℤ)*20))) :
    ∃ v, (col (front U 20 a d)).rootMultiplicity v = 20 := by
  subst U
  have ht := hs.top hw
  have hg := hs.front_degree ha hd
  obtain ⟨hf,hc⟩ := hp.reverse_face ht (by omega)
  change _ = col (front (invert 2 40 P) 20 a d) at hc
  rw [← hc] at hg ⊢
  exact h.single hf (by simp [hd]) (by simp; omega) (by simp; omega) (by simp; ring) hg

/-- Each block remains a single root through all inward slopes below two.
Translations of degree one lift to translations of degree one before inversion. -/
theorem Column.width (h : Column P Q R f J b) (hq : Level (dir 1 2) P 40)
    (hs : Starts (center z (invert 2 40 P)) 20) :
    ∃ d, Bound (inward 2 1) (subst (x K) (shiftY 1 d) (center z (invert 2 40 P))) (-40) := by
  let V := center z (invert 2 40 P)
  have step : ∀ {A B T R : Plane K}, Column A B T f J b → Level (dir 1 2) A 40 →
      invert 2 40 A = R → Starts R 20 →
      Bound (inward 2 1) R (-40) ∨
        Wide (front R 20 1 1) ∧ ∃ d, ∀ a b : ℕ, 0 < a → 0 < b →
          Wide (front (subst (x K) (shiftY 1 d) R) 20 a b) → b < a := by
    intro A B T R g hB he hr
    obtain ⟨a,b,ha,hb,hl,hw,ht⟩ := slope hr (by decide) (by decide : 0 < 40)
    rcases lt_or_ge (a*20) (b*40) with hlt|hle
    · obtain ⟨hc,hf⟩ := ht hlt
      have hh : Split R R (front R 20 a b) 1 1 20 a b :=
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
  have g := h.shear (by decide : 0 < 2) (by decide) z
  have hv := hq.subst (bound_x K _) (bound_shiftY (n := 2) (by decide) z)
  have he : invert 2 40 (subst (x K) (shiftY 2 z) P) = V := reindex_shear (by decide) _ _ _
  rcases step g hv he hs with hk|⟨_,d,hd⟩
  · exact ⟨0,by simpa [V,shiftY] using hk⟩
  have he' := hv.reverse_shift (m := 1) (n := 1) (by decide) d
  change invert 2 40 _ = subst _ _ (invert 2 40 _) at he'
  rw [he] at he'
  have hr := hs.shift (show border (shiftY 1 d) = X by simp [shiftY])
  have hg := g.shear (by decide : 0 < 1) (by decide) d
  have hw := hv.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) d)
  rcases step hg hw he' hr with hk|⟨hf,_⟩
  · exact ⟨d,hk⟩
  exact (lt_irrefl 1 (hd 1 1 (by decide) (by decide) hf)).elim

end J2.Sixteen
