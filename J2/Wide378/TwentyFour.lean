module

public import J2.Wide378.Octuple
public import J2.Wide378.Second

/-! # A full cubic orbit of octuple points -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite ThreeCycle

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G S T : Plane K} {f : K[X]} {z t a b J v : K}
    {i j k l N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem quad_character (h : Cover.Character 1 3 0 Q) (a : K) :
    Cover.Character 1 3 2 (quadWeight a*Q) := by
  intro c hc
  have hh := h c hc
  have hn : c ≠ 0 := fun he => by simp [he] at hc
  simp only [dilate,pow_zero,inv_one,map_one,one_mul,pow_one] at hh
  rw [dilate,pow_one,map_mul,hh,quadWeight,map_mul,map_sub,map_mul,subst_C,subst_y,subst_x]
  rw [show MvPolynomial.C c*y K*(MvPolynomial.C c*y K-
      MvPolynomial.C a*(MvPolynomial.C c*x K)) = MvPolynomial.C (c^2)*quadWeight a by
        rw [quadWeight,map_pow]; ring,
    ← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero 2 hn),map_one,one_mul,quadWeight]

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_quad (t : Tie P Q 2 3 24 2 3) (hv : Value P (quadWeight a*Q) 48 256 20 0) :
    AtIndex (focus 2 3 48 P) (quadWeight a*focus 2 3 72 Q) 48 160 6 0 := by
  have hh : zoom 2 3 Q = x K^(2*72)*focus 2 3 72 Q := by
    have hq : Bound (inward 2 3) Q (-((↑(2:ℕ):ℤ)*↑(72:ℕ))) := t.second
    rw [focus,← Nat.cast_mul]
    rw [← Nat.cast_mul] at hq
    exact zoom_eq hq
  refine hv.zoom_to (by decide) t.ap t.bp t.first (n := 4+2*72) ?_ rfl (by decide)
  rw [map_mul,hh,pow_add]
  suffices zoom 2 3 (quadWeight a) = x K^4*quadWeight a by
    rw [this]; exact mul_mul_mul_comm _ _ _ _
  simp only [quadWeight,zoom,map_mul,map_sub,subst_x,subst_y,subst_C]
  ring

theorem nonzero24 (h : Chart P Q 2 3 18 2 24)
    (hv : Value P (quadWeight a*Q) 48 256 20 0) : False := by
  obtain ⟨H,L,t,c,s,ho,hl⟩ := opening24 h
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := s.normalized t
  obtain ⟨u,hu,h₁⟩ := (masses_mem L).mp (show 8 ∈ masses L by simp [hl])
  have hu' : u ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hu))
  obtain ⟨l,b⟩ := cycle hu'
  have hz (w : K) (hw : w ∈ l) : w ≠ 0 :=
    fun he => b.ne ((b.roots _ hw).symm.trans (by simp [he]))
  have h₃ (w : K) (hw : w ∈ l) : (GD.unitLeading (col H)).rootMultiplicity w = 8 := by
    rw [ho.order (hz _ hw),b.roots _ hw,h₁]
  obtain ⟨w,hw,ht⟩ := (zoom_quad t hv).all_roots (r := 2) (m := 24) hp ha hm hd
    (by decide) (by decide) (by decide) b.nodup
    (by intro x hx; rw [h₃ x hx]; decide)
    (by rw [List.map_congr_left h₃,List.map_const',b.length]; decide)
  have h₅ (x : K) (hx : x ∈ l) : Value (center x (focus 2 3 48 P))
      (center x (quadWeight a*focus 2 3 72 Q)) 16 160 6 (w x) := by
    simpa only [h₃ _ hx] using ht x hx
  obtain ⟨z,hz'⟩ := List.exists_mem_of_length_pos (show 0 < l.length by rw [b.length]; decide)
  have cp := Bound.focus_character (m := 2*24) (a := 2) (b := 3) t.first t.bp
    (u := 1) (by decide) (by decide)
  have cq := Bound.focus_character (m := 3*24) (a := 2) (b := 3) t.second t.bp
    (u := 1) (by decide) (by decide)
  rw [b.total_at cp (quad_character cq a) (b := 1) (by decide) (by decide)
    (by decide) (by decide) w h₅ hz'] at hw
  have he := h₅ z hz'
  rw [(mul_eq_zero.mp hw).resolve_left (by norm_num)] at he
  have hi := h₃ z hz'
  rw [GD.unit_order (s.col_ne t.bp)] at hi
  have hc := h.child t c s z hi (by decide)
  exact leading hc (hz _ hz') he

theorem track26 (g : Routed P Q H z 2 3 90 36 90 36 3 1 18 2 24 ⟨90,9,[]⟩) : False := by
  obtain ⟨U,V,f,J,h,hp⟩ := input g.toBranch (by decide) (by decide) (by decide +kernel)
  obtain ⟨_,_,a,h,hv⟩ := h.second_zero hp
  exact nonzero24 (h.at_zero h.mark (by decide)) hv

end J2.Wide378
