module

public import J2.SeventeenPair.Weighted

/-! # The two exterior branches exclude a marked root of order seventeen -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem descend (g : Seventeen.Marked 21 P Q F J)
    (hr : AtIndex (ramify 2 P) (ramify 2 W) 42 (2*100) (2*i) 0) (hi : i < 100) :
    AtIndex P W 42 100 i 0 := by
  obtain ⟨B,R,hb,_,he⟩ := hr.unramify (by decide) (by decide) hi
    (by rw [g.first]; exact g.monic.pow _) (by rw [g.first,natDegree_pow,g.degree])
  exact ⟨B,R,hb,he⟩

theorem Frame.select (h : Frame U V P Q) (g : Seventeen.Marked 21 P Q F J)
    (s : Arcs U f G a b c d) : Value P (inner a b c d*Q) 34 100 8 0 := by
  have hh := h.weighted s
  obtain ⟨hu,hp⟩ := read_at h.link.first
  have ht := hh.zoom_to (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) hu (h.numerator _ _ _ _) (j := 2*8) rfl (M := 2*100) (by decide)
  unfold Cluster.focus at ht
  rw [hp] at ht
  obtain ⟨B,R,hr,hb,he⟩ := ht.unramify (by decide) (by decide) (by decide)
    (by rw [g.first]; exact g.monic.pow _) (by rw [g.first,natDegree_pow,g.degree])
  have hm (z : K) : (border B).rootMultiplicity z = 2*F.rootMultiplicity z := by
    rw [hb,g.first,order_pow g.monic.ne_zero]
  have hv := hr.select_power (i := 8) (show (border B).rootMultiplicity 0 = 34 by
    rw [hm,g.root]) (by decide) (by decide) (by decide) (g.source.multiple _) (by
      intro z hz _
      rw [hm]
      have := g.light z hz
      norm_num
      omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

variable {T₀ : ℕ → ℕ → K}

omit [CharZero K] [IsAlgClosed K] in
theorem moment_identity (t : Seventeen.Values P Q T₀) (h : Seventeen.Site P Q F G S u J)
    (hv : Value P (inner a b c d*Q) 34 100 8 0) : T₀ 8 4 = d*T₀ 7 3 := by
  have h₄ := (t 7 (by decide) 4).early (by decide) (by decide : 0 < 1)
    (by decide : 0 < 3) h.p (n := 55) ((Seventeen.weight_y K 4).mul h.q) (by decide) (by decide)
  have h₅ := (t 7 (by decide) 5).early (by decide) (by decide : 0 < 1)
    (by decide : 0 < 3) h.p (n := 56) ((Seventeen.weight_y K 5).mul h.q) (by decide) (by decide)
  have h₆ := (t 7 (by decide) 6).early (by decide) (by decide : 0 < 1)
    (by decide : 0 < 3) h.p (n := 57) ((Seventeen.weight_y K 6).mul h.q) (by decide) (by decide)
  have hw := (((((t 7 (by decide) 6).pad a 1).add
    ((t 7 (by decide) 5).pad b 1)).add ((t 7 (by decide) 4).pad c 1)).add
      ((t 7 (by decide) 3).pad d 1)).add ((t 8 (by decide) 4).pad (-1) 0)
  have he : Value P (inner a b c d*Q) 34 100 8
      (a*T₀ 7 6 + b*T₀ 7 5 + c*T₀ 7 4 + d*T₀ 7 3 + -1*T₀ 8 4) := by
    convert hw using 1
    simp only [inner,symbol,map_pow,map_mul,map_add,vertical_C,vertical_X,map_one,map_neg]
    ring
  have hh := he.unique hv (by decide)
  rw [h₄,h₅,h₆] at hh
  linear_combination -hh

theorem Frame.moments (h : Frame U V P Q) (g : Seventeen.Marked 21 P Q F J)
    (s : Arcs U f G a b c d) (t : Seventeen.Values P Q T₀) :
    T₀ 7 2 = 0 ∧ T₀ 7 1 = 0 ∧ T₀ 8 4 = d*T₀ 7 3 := by
  obtain ⟨_,_,_,hs⟩ := g.site
  refine ⟨Marked.zero g t (by decide) (descend g ?_ (by decide)),
    Marked.zero g t (by decide) (descend g ?_ (by decide)),
    moment_identity t hs (h.select g s)⟩
  · simpa only [map_mul,map_pow,ramify_y] using h.link.read_precision (k := 38)
      (j := 2) (i := 14) (N := 400) (W := 200) h.light (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  · simpa only [map_mul,map_pow,ramify_y] using h.link.read_precision (k := 37)
      (j := 1) (i := 14) (N := 400) (W := 200) h.light (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl (by decide)

theorem Frame.impossible (h : Frame U V P Q) (g : Seventeen.Marked 21 P Q F J)
    (hr : F.rootMultiplicity 1 = 2) : False := by
  obtain ⟨f,G,b,c,d,s⟩ := h.arcs
  obtain ⟨H,S,Z,z,hz⟩ := inside_of_moments g hr (n := 5) h.degree (d := d)
    (fun _ t => h.moments g s t)
  exact incompatible hz (h.variance_degree s.left s.right s.first s.second)
    (h.cubic_degree s.left s.right s.first s.second s.near s.far)
    (contact_of_flux g h.flux hz (by simp)) (contact_of_flux g h.flux hz (by simp))

end J2.SeventeenPair
