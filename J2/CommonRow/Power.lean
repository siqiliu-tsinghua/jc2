module

public import J2.CommonRow.Arc
public import J2.Approx.PowerZoom

/-! # The first power error on a light arc selected by the common index -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q : Plane K} {f g p : K[X]} {J z : K}
    {r s D c B i k L n m q : ℕ}

theorem PowerRow.translate (h : PowerRow n P q f) (he : p.eval 0 = z) :
    PowerRow n (translateY p P) q (f.comp (X+C z)) := by
  obtain ⟨U,V,hu,hv⟩ := h.repr
  refine ⟨h.pos,mt comp_X_add_C_eq_zero_iff.mp h.nz,translateY p U,translateY p V,?_,?_⟩
  · rw [← map_pow,← map_sub,hu,map_mul,map_pow,translateY,subst_x]
  rw [translateY,border_subst,map_add,border_y,border_along,he,hv]

namespace CommonRow

variable [CharZero K] [IsAlgClosed K]

theorem Index.light_power (hi : Index r s D ((r+s)*D-c) P Q f i)
    (hlt : i < (r+s)*D-c) (h : Face r s D c B P Q f J)
    (hz : f.rootMultiplicity z = k) (hk : 0 < k) (hd : D = L*k) (hc : c < L)
    (test : ∀ j : ℕ, 0 < j → j < r*k → r*D ∣ i*j → False)
    (hn : 1 < n) (hm : 0 < m) (he : r*k = n*m) (hr : PowerRow n P q g) :
    (n-1)*m ≤ g.rootMultiplicity z ∨ r*D ≤ q+L*g.rootMultiplicity z := by
  obtain ⟨p,hp,hb,_⟩ := hi.light_arc hlt h hz hk hd hc
    (fun _ _ j _ _ _ _ hj hj' hj'' _ _ _ _ => test j hj hj' hj'')
  have hs := arc_starts h.first h.monic.ne_zero hz hp
  have hh : L*(n*m) = r*D := by rw [← he,hd];ring
  rw [he] at hs
  have hb' : Bound (inward L 1) (translateY p P) (-((L:ℤ)*↑(n*m:ℕ))) := by
    rw [← Nat.cast_mul,hh]
    exact hb
  have ha : PowerContact n P z (n*m) L 1 (translateY p P) :=
    ⟨hs,hb',fun h => h.translate hp⟩
  simpa only [hh,one_mul] using ha.order hr hn hm (by decide)

end CommonRow
end J2
