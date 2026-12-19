module

public import J2.ThreeEightyFour.Eleven
public import J2.Eleven372.End
public import J2.Moment.BoxQuotient

/-! # Two elevenfold points and the seven moments at horizontal height 72 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Double
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

open Eleven372 Moment

omit [CharZero K] in
/-- A common normalization for the unweighted reading and the cubic test. -/
theorem normalize (h : Face 3 4 3 2 24 P Q f J) (hw : w ≠ 0)
    (h₀ : f.rootMultiplicity z = 11) (h₁ : f.rootMultiplicity (w+z) = 11)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 11) :
    ∃ j a b, Pair (dilate 1 w (w^72)⁻¹ (center z P))
      (dilate 1 w (w^96)⁻¹ (center z Q)) (scaled w 24 (f.comp (X+C z))) j a b := by
  have hu := h.translate z
  obtain ⟨j,hj⟩ := hu.rescale hw
  have he (t : K) : (scaled w 24 (f.comp (X+C z))).rootMultiplicity t =
      f.rootMultiplicity (w*t+z) := by
    rw [scaled_order_at hw hu.monic.ne_zero,order_comp h.monic.ne_zero
      (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C]
  exact ⟨j,normalized hj (by rw [he,mul_zero,zero_add,h₀])
    (by rw [he,mul_one,h₁]) (fun t => by rw [he]; exact hs _)⟩

theorem third (h : Face 3 4 3 2 24 P Q f J) (hw : w ≠ 0)
    (h₀ : f.rootMultiplicity z = 11) (h₁ : f.rootMultiplicity (w+z) = 11)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 11)
    (hr : Piece P Q T R 72 40) : entry R 3 71 ≠ 0 := by
  obtain ⟨j,a,b,t⟩ := normalize h hw h₀ h₁ hs
  intro he
  apply t.survives ((hr.shift z).scale 1 hw (inv_ne_zero (pow_ne_zero 72 hw)) (w^96)⁻¹)
  rw [entry_dilate,shift_entry hr.low (by decide) z 3,he,mul_zero]

theorem early (h : Face 3 4 3 2 24 P Q f J)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 11)
    (hr : Piece P Q T R 72 40) : X^3 ∣ slice R 71 := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [slice_coeff]
  by_contra hn
  obtain ⟨u,k,B,Y,hk,_,hz,hy,hb,he⟩ := hr.pole (by decide) (by omega : i < 40) hn
  rw [h.first,order_pow h.monic.ne_zero] at hz
  rcases hs u with hm|hm
  · have ht := hy.weight hk hb (by omega : i+2*(3*3) < 40) he (h.source.centered u) (by omega)
    rw [show k = 3 by omega] at ht
    omega
  rw [hm] at hz
  subst k
  have hh := h.translate u
  have ht := TwoForty.ElevenFace.tie hh (by rw [order_comp h.monic.ne_zero
    (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C,zero_add,hm])
  have hv : Value (center u P) (center u Q) 33 40 i (entry Y i 32) := ⟨_,_,hy,hb,rfl⟩
  exact he (hv.early (by decide) ht.ap ht.bp ht.first ht.second (by omega) (by decide))

theorem impossible (h : Face 3 4 3 2 24 P Q f J) (hw : w ≠ 0)
    (h₀ : f.rootMultiplicity z = 11) (h₁ : f.rootMultiplicity (w+z) = 11)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 11)
    (hp : Box P 9 72) (hq : Box Q 12 96) : False := by
  obtain ⟨j,a,b,t⟩ := normalize h hw h₀ h₁ hs
  have box {m n : ℕ} {U : Plane K} (hu : Box U m n) :
      Box (dilate 1 w (w^n)⁻¹ (center z U)) m n := by
    exact ⟨(hu.left.subst (bound_x _ _) (bound_center (by decide) _)).dilate _ _ _,
      (shift_bound hu.right z).dilate _ _ _⟩
  have ht : (slice (dilate 1 w (w^72)⁻¹ (center z P)) 72).eval 0 = 1 := by
    rw [slice_border,t.first,← show ((scaled w 24 (f.comp (X+C z)))^3).natDegree = 72
      by rw [natDegree_pow,t.degree]]
    exact (t.monic.pow 3).coeff_natDegree
  apply t.incompatible
  apply Vanishing.cubic
  intro l hl
  exact (box hp).cutoff (box hq) ht (by decide) (d := 3) rfl (by omega) (by omega)
    t.equation (k := 1) (by decide) (by decide) (by decide)

end J2.ThreeEightyFour.Double

namespace J2.ThreeEightyFour
open Polynomial Residue Poles Moment ElevenLink

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track16 (g : Routed P Q H z 3 4 72 24 69 24 3 1 3 2 11 ⟨69,3,[]⟩) : False := by
  obtain ⟨hz,hs⟩ := Eleven372.pattern g.toBranch
  let f := GD.unitLeading (col H)
  by_cases h : ∀ t, t ≠ z^3 → f.rootMultiplicity t ≤ 1
  · obtain ⟨U,V,f,J,t⟩ := frame_direct (B := 24) g.toBranch g.centered
      (by decide) ⟨by decide,hz,h⟩
    exact TwoForty.ElevenFace.impossible t.toFace t.mark.root (by decide) (by decide)
      t.mark.simple (t.moment_of_height (by decide) (by decide))
  push Not at h
  obtain ⟨t,ht,hn⟩ := h
  have hw := sub_ne_zero.mpr ht
  have h₁ : f.rootMultiplicity (t-z^3+z^3) = 11 := by
    rw [sub_add_cancel]
    exact (hs t).resolve_left (by exact not_le.mpr hn)
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hq := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hd := hT.top_orders.1
  have ha := pow_ne_zero n hd
  obtain ⟨U,V,D,W,J,hf,hw',_,hx⟩ := g.toBranch.face_piece hp (by decide) (e := 6)
    rfl (N := 40) (by decide) hr
  have hu : (slice W 71).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact Double.third hf hw hz h₁ hs hw'
  obtain ⟨hn',hord⟩ := hx.ramified_order (by decide) (mul_ne_zero ha hd)
    (by decide : 3 < 40) (Double.early hf hs hw') hu
  obtain ⟨p,ht',h₂,h₃⟩ := hT.crossing_shift (hT.only_center g.centered (by decide))
    (by decide : 0 < 3) rfl hr ha hn' (by omega) g.leading_left.bound g.leading_right.bound
  obtain ⟨a,b,J,_,_,hf⟩ := Cover.face_coordinates g.toBranch
  apply Double.impossible (hf.move ht') hw hz h₁ hs
  · constructor
    · rw [translateY,map_mul,subst_C]
      exact h₂.C_mul a
    exact ((reindex_y _ hp.bound).C_mul a).subst (bound_x _ _)
      ((bound_y _ _).add ((along_bound _).mono (by decide)))
  constructor
  · rw [translateY,map_mul,subst_C]
    exact h₃.C_mul b
  exact ((reindex_y _ hq.bound).C_mul b).subst (bound_x _ _)
    ((bound_y _ _).add ((along_bound _).mono (by decide)))

end J2.ThreeEightyFour
