module

public import J2.LongSeventeen.Read
public import J2.Residue.FirstWidth
public import J2.Residue.Dilate

/-! # Removing the first light double poles in row nine -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] {P Q R G T : Plane K} {H : K[X]}
    {v w a b c d J z : K} {i j k l m n : ℕ} {M : ℕ → ℕ → K}
variable [CharZero K] [IsAlgClosed K] {f g s : K[X]} {u : K}

theorem select (h : Marked 24 P Q H J) (r : Read P (G*Q) 9 v)
    (hg : ∀ t : K, t ≠ 0 → H.rootMultiplicity t = 2 → (border G).eval t = 0) :
    Value P (G*Q) 34 160 9 v := by
  obtain ⟨A,R,hR,hA,rfl⟩ := r
  have he : (border P).rootMultiplicity 0 = 34 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  suffices Value (center 0 P) (center 0 (G*Q)) 34 160 9 (entry R 9 (48-1)) by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using this
  apply hR.select_local (by rw [hA,he]) (by decide) (by decide) (by decide)
  intro t l w ht hl he hv
  by_contra hn
  have hs := (h.source.centered t).multiple (center t G)
  rw [h.first,order_pow h.monic.ne_zero] at he
  rw [map_mul] at hv
  obtain ⟨B,W,hw,hb,rfl⟩ := hv
  have hh := h.light t ht
  have hh' := hw.power_weight hl hb (by decide) hn hs (by omega)
  have hl' : l = 4 := by omega
  subst hl'
  have hp := hw.power_sharp hl hb (by decide) hn hs (by decide) (by decide) (by decide)
  have hq : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (center t P) (-((↑(1:ℕ):ℤ)*4)) := hp
  have hz := hw.zoom hl hb (by decide : 0 < 1) (by decide : 0 < 1) hq
    (l := 1+80) (by decide)
  obtain ⟨V,hV⟩ := zoom_factor (hg t ht (by omega))
  rw [map_mul,hV,mul_assoc] at hz
  obtain ⟨U,hu,he'⟩ := hz.unpad
  have hu' : entry U 11 (4-1) ≠ 0 := by
    rw [← entry_pad U 11 (4-1) 1,← he',show 11+1 = 1*9+1*(4-1) by rfl,
      entry_zoom 1 (by decide)]
    exact hn
  have hj := (h.source.centered t).change (by decide) (a := 1) (b := 1) (k := 4) (by decide) hq
  have := hu.power_global (by decide) (by decide) hu' (hj.multiple V) (by decide)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem local_value (h : Marked 24 P Q H J) (r : Read P G 9 v) :
    ∃ w, Value P G 34 160 9 w := by
  obtain ⟨A,R,ht,hA,rfl⟩ := r
  have he : (border P).rootMultiplicity 0 = 34 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hr : Piece P G A R (1*48) 160 := ht
  obtain ⟨_,_,_,w,_,_,_,_,_,_,hv,_⟩ := hr.at_root (f := border A) (pow_one _).symm
    ht.monic.border_monic ht.monic.border_degree (by rw [hA,he]) (by decide) (by decide) (by decide)
    (by decide : 9 < 160)
  exact ⟨w,by simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,one_mul] using hv⟩

end J2.LongSeventeen
