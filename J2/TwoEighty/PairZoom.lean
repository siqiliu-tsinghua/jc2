module

public import J2.TwoEighty.DoubleCover
public import J2.Cluster.Normalized
public import J2.Residue.CarryPowers

/-! # A corrected quintic weight at a pair of triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open MvPolynomial Cover Residue Sixfold

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}
open Cluster

def line (a t u : K) :=
  2*C a*(y K-C t-C u*x K) + x K*(y K-C t)^2

def probe (a t u b w l m : K) :=
  (C a+x K*y K)*(line a t u*line a b w) +
    C l*x K^2*(2*C a*y K+x K*y K^2) + C m*x K^2*(C a+x K*y K)

theorem probe_zoom (a t u b w l m : K) :
    zoom 1 1 (center a (extended a t u b w l m)) = x K^2*probe a t u b w l m := by
  have hc (z v : K) : zoom 1 1 (center a (conic a z v)) = x K*line a z v := by
    simp only [conic,zoom,center,line,map_pow,map_sub,map_add,map_mul,map_ofNat,subst_C,
      subst_x,subst_y,pow_one]
    ring
  simp only [extended,weight,map_add,map_mul,hc]
  simp only [probe,zoom,center,map_add,map_sub,map_pow,subst_y,subst_x,subst_C,pow_one]
  ring

theorem Frame.pair_zoom [CharZero K] [IsAlgClosed K] (h : Frame 2 2 6 P Q f J a c d)
    (ht : Tie (center a P) (center a Q) 2 5 6 1 1) (t u b w l m : K) :
    AtIndex ((focus 1 1 12 (center a P))^2)
      (probe a t u b w l m*focus 1 1 30 (center a Q)) 24 140 13 0 := by
  have hh := h.moment t u b w l m
  rw [map_pow,map_mul] at hh
  have he : focus 1 1 24 (center a P^2) = focus 1 1 12 (center a P)^2 :=
    ht.first.reindex_pow 1 2
  rw [← he]
  apply hh.zoom_to (by decide) ht.ap ht.bp (ht.first.inward_power 2) (n := 32) _ rfl (by decide)
  have hq : zoom 1 1 (center a Q) = x K^30*focus 1 1 30 (center a Q) := zoom_eq ht.second
  rw [map_mul,probe_zoom,hq]
  ring

end J2.TwoEighty
